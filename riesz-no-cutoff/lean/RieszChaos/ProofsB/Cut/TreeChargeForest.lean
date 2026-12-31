module

public import RieszChaos.ProofsB.Cut.TreeChargeChart

@[expose] public section
namespace RieszChaos.ProofsB

variable {N q : ℕ} {A : Type*}

open Finset Set

def cut_charge_rank (f : Fin q → CutChargeIndex N) : CutChargeEdges f → ℕ
  | .inl (_,false) => 1
  | .inl (_,true) => 2
  | .inr _ => 2

noncomputable def cut_charge_data (f : Fin q → CutChargeIndex N)
    (g : CutChargeEdges f → A) (x : A) (k : Fin N) : A := by
  classical
  exact if h : ∃ a, cut_charge_child f a = k then g h.choose else x

theorem cut_charge_data_child {f : Fin q → CutChargeIndex N}
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (g : CutChargeEdges f → A) (x : A) (a : CutChargeEdges f) :
    cut_charge_data f g x (cut_charge_child f a) = g a := by
  classical
  have h : ∃ b, cut_charge_child f b = cut_charge_child f a := ⟨a,rfl⟩
  unfold cut_charge_data
  rw [dite_eq_left h, cut_charge_child_injective f hf h.choose_spec]

theorem cut_charge_data_root {f : Fin q → CutChargeIndex N}
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (g : CutChargeEdges f → A) (x : A) (t : Fin q) :
    cut_charge_data f g x (cut_charge_root (f t)) = x := by
  unfold cut_charge_data
  exact dite_eq_right (fun ⟨a,ha⟩ => cut_charge_no_root f hf t a ha)

noncomputable def cut_charge_forest (f : Fin q → CutChargeIndex N)
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j)))) :
    CutForest (N := N) (CutChargeEdges f) 2 where
  child := cut_charge_child f
  parent k := cut_charge_data f (cut_charge_parent f) k k
  depth := cut_charge_data f (cut_charge_rank f) 0
  bound k := by
    classical
    unfold cut_charge_data
    split
    next h => rcases h.choose with ⟨t,b⟩|t
              · cases b <;> simp [cut_charge_rank]
              · simp [cut_charge_rank]
    next => decide
  lower k hk := by
    classical
    have ha : ∃ a, cut_charge_child f a = k := by
      by_contra H
      simp only [cut_charge_data,dite_eq_right H] at hk
      omega
    obtain ⟨a,rfl⟩ := ha
    rw [cut_charge_data_child hf, cut_charge_data_child hf]
    rcases a with ⟨t,b⟩|t
    · cases b
      · change cut_charge_data f _ _ (cut_charge_root (f t)) < 1
        rw [cut_charge_data_root hf]
        decide
      · change cut_charge_data f _ _
            (if (f t).2.1.val.1 = (f t).2.2.val.1 then cut_charge_root (f t)
            else cut_twoVisitMark (f t).1.1 (f t).1.2 (f t).2.1.val.2) < 2
        by_cases ht : (f t).2.1.val.1 = (f t).2.2.val.1
        · rw [ite_eq_left ht,cut_charge_data_root hf]
          decide
        · rw [ite_eq_right ht]
          cases hb : (f t).2.1.val.2 <;>
            simp only [cut_twoVisitMark,hb,Bool.false_eq_true,ite_false,ite_true]
          · change cut_charge_data f _ _ (cut_charge_root (f t)) < 2
            rw [cut_charge_data_root hf]
            decide
          · change cut_charge_data f _ _ (cut_charge_child f (.inl (t,false))) < 2
            rw [cut_charge_data_child hf]
            simp [cut_charge_rank]
    · change cut_charge_data f _ _ (cut_charge_parent f (.inr t)) < 2
      unfold cut_charge_parent
      cases hb : (f t).2.2.val.2 <;> simp only [cut_twoVisitMark,hb,Bool.false_eq_true,ite_false,ite_true]
      · change cut_charge_data f _ _ (cut_charge_root (f t)) < 2
        rw [cut_charge_data_root hf]
        decide
      · change cut_charge_data f _ _ (cut_charge_child f (.inl (t,false))) < 2
        rw [cut_charge_data_child hf]
        simp [cut_charge_rank]
  active a := by
    rw [cut_charge_data_child hf]
    rcases a with ⟨t,b⟩|t
    · cases b <;> simp [cut_charge_rank]
    · simp [cut_charge_rank]
  cover k hk := by
    classical
    by_contra H
    simp only [cut_charge_data,dite_eq_right H] at hk
    omega
  injective := cut_charge_child_injective f hf

theorem cut_charge_forest_root {f : Fin q → CutChargeIndex N}
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (t : Fin q) : (cut_charge_forest f hf).depth (cut_charge_root (f t)) = 0 :=
  cut_charge_data_root hf _ _ _

theorem cut_charge_forest_parent {f : Fin q → CutChargeIndex N}
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (a : CutChargeEdges f) :
    (cut_charge_forest f hf).parent ((cut_charge_forest f hf).child a) = cut_charge_parent f a :=
  cut_charge_data_child hf _ _ _

theorem cut_charge_seed_parent {f : Fin q → CutChargeIndex N}
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (a : CutChargeTriangle f) (b : Bool) :
    (cut_charge_forest f hf).parent ((cut_charge_forest f hf).child (cut_charge_seed f (a,b))) =
      cut_charge_root (f a) := by
  rw [cut_charge_forest_parent hf]
  cases b
  · rfl
  · change (if _ then _ else _) = _
    rw [ite_eq_left a.property]

end RieszChaos.ProofsB
