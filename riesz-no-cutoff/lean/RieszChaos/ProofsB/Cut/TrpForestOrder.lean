module

public import RieszChaos.ProofsB.Cut.ForestSection
public import RieszChaos.ProofsB.Cut.TrpIncidentLabels

@[expose] public section

namespace RieszChaos.ProofsB

open Finset

/-- Number the root first and give each subsequent vertex an earlier parent. -/
noncomputable def cut_triple_ordered_forest {N n : ℕ}
    (v : Fin (n+1) → Fin N) (hv : Function.Injective v)
    (p : Fin n → Fin (n+1)) (hp : ∀ a, (p a).val < a.val + 1) :
    CutForest (N := N) (Fin n) n := by
  classical
  let c : Fin n → Fin N := fun a => v a.succ
  have hc : Function.Injective c := fun _ _ h => Fin.succ_injective _ (hv h)
  let d : Fin N → ℕ := fun k => if h : ∃ a, c a = k then h.choose.val+1 else 0
  let P : Fin N → Fin N := fun k => if h : ∃ a, c a = k then v (p h.choose) else k
  have hdc (a : Fin n) : d (c a) = a.val+1 := by
    have h : ∃ b, c b = c a := ⟨a,rfl⟩
    dsimp [d]
    rw [dite_eq_left h, hc h.choose_spec]
  have hdv (a : Fin (n+1)) : d (v a) = a.val := by
    refine Fin.cases ?_ (fun b => hdc b) a
    have h : ¬∃ b, c b = v 0 := by
      rintro ⟨b,hb⟩
      exact Fin.succ_ne_zero b (hv hb)
    exact dite_eq_right h
  refine ⟨c,P,d,?_,?_,?_,?_,hc⟩
  · intro k
    by_cases h : ∃ a, c a = k
    · exact (dite_eq_left h).trans_le (Nat.succ_le_of_lt h.choose.isLt)
    · simp [d,h]
  · intro k hk
    by_cases h : ∃ a, c a = k
    · rw [show P k = v (p h.choose) from dite_eq_left h, hdv,
        show d k = h.choose.val + 1 from dite_eq_left h]
      exact hp _
    · simp [d,h] at hk
  · intro a
    rw [hdc]
    omega
  · intro k hk
    by_contra h
    simp [d,h] at hk

theorem cut_triple_ordered_child {N n : ℕ} (v : Fin (n+1) → Fin N)
    (hv : Function.Injective v) (p : Fin n → Fin (n+1))
    (hp : ∀ a, (p a).val < a.val+1) (a : Fin n) :
    (cut_triple_ordered_forest v hv p hp).child a = v a.succ := rfl

theorem cut_triple_ordered_parent {N n : ℕ} (v : Fin (n+1) → Fin N)
    (hv : Function.Injective v) (p : Fin n → Fin (n+1))
    (hp : ∀ a, (p a).val < a.val+1) (a : Fin n) :
    (cut_triple_ordered_forest v hv p hp).parent (v a.succ) = v (p a) := by
  classical
  have h : ∃ b : Fin n, v b.succ = v a.succ := ⟨a,rfl⟩
  change (if h : ∃ b : Fin n, v b.succ = v a.succ then v (p h.choose) else v a.succ) = _
  rw [dite_eq_left h, Fin.succ_injective _ (hv h.choose_spec)]

/-- Match an edge irrespective of its orientation in the forest. -/
def cut_triple_edge {N m : ℕ} {ι : Type} (T : CutForest (N := N) ι m)
    (e : ι) (i j : Fin N) : Prop :=
  {T.child e, T.parent (T.child e)} = ({i,j} : Finset (Fin N))

theorem cut_triple_edge_comm {N m : ℕ} {ι : Type} (T : CutForest (N := N) ι m)
    (e : ι) (i j : Fin N) : cut_triple_edge T e i j ↔ cut_triple_edge T e j i := by
  simp only [cut_triple_edge, Finset.pair_comm i j]

theorem cut_triple_ordered_edge {N n : ℕ} (v : Fin (n+1) → Fin N)
    (hv : Function.Injective v) (p : Fin n → Fin (n+1))
    (hp : ∀ a, (p a).val < a.val+1) (a : Fin n) :
    cut_triple_edge (cut_triple_ordered_forest v hv p hp) a (v a.succ) (v (p a)) := by
  rw [cut_triple_edge, cut_triple_ordered_child, cut_triple_ordered_parent]

end RieszChaos.ProofsB
