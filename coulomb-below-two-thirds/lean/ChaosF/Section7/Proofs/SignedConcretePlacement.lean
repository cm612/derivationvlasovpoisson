module

public import ChaosF.Section7.Proofs.SignedConcreteTrees
public import ChaosF.Section7.Proofs.SignedPlacementMeasure

@[expose] public section
namespace ChaosF.S7
open Set ChaosF.Proofs

/-- Reroot an actual placement sum without changing the underlying
labelled tuple, its adaptive coefficient, or the retained source set. -/
theorem signed_concrete_placement {α : Type*} {N m : ℕ}
    (left right : Fin m → Fin (m+1)) (s : Fin (m+1))
    (hs : SignedTreeEnumeration left right s)
    (f : Fin m → α → α → ℝ) (hf : ∀ e x y, f e x y = f e y x) :
    ∃ (e : Fin m ≃ Fin m) (v : Fin (m+1) ≃ Fin (m+1))
      (parent : Fin m → Fin (m+1)),
      (∀ j, (parent j).val < j.val+1) ∧
      ∀ (w : (Fin (m+1) → Fin N) → ℝ) (Z : Fin N → α) (i : Fin N),
        (∑ t : Fin (m+1) → Fin N, if t s = i then
          w t * coarseTupleValue (fun z => ∏ j, f j (z (left j)) (z (right j))) t Z
          else 0) =
        signedPlacement parent (fun j => f (e j)) (fun t => w (t ∘ v.symm)) Z i := by
  classical
  obtain ⟨vv,ee,parent,hv,he,hr,hp⟩ := hs
  let e := Equiv.ofBijective ee ⟨he,Finite.injective_iff_surjective.mp he⟩
  let v := Equiv.ofBijective vv ⟨hv,Finite.injective_iff_surjective.mp hv⟩
  let perm : (Fin (m+1) → Fin N) ≃ (Fin (m+1) → Fin N) :=
    { toFun := fun t => t ∘ v
      invFun := fun t => t ∘ v.symm
      left_inv := by intro t; funext j; simp
      right_inv := by intro t; funext j; simp }
  refine ⟨e,v,parent,fun j => (hp j).1,?_⟩
  intro w Z i
  let g := fun t : Fin (m+1) → Fin N => if t 0 = i then
    w (t ∘ v.symm)*coarseTupleValue (signedTreeTest parent (fun j => f (e j)) univ) t Z else 0
  have hh (t : Fin (m+1) → Fin N) :
      (∏ j, f (e j) (Z (t (v (parent j)))) (Z (t (v j.succ)))) =
        ∏ j, f j (Z (t (left j))) (Z (t (right j))) := by
    calc
      _ = ∏ j, (fun k => f k (Z (t (left k))) (Z (t (right k)))) (e j) := by
        apply Finset.prod_congr rfl
        intro j _
        change f (ee j) (Z (t (vv (parent j)))) (Z (t (vv j.succ))) =
          f (ee j) (Z (t (left (ee j)))) (Z (t (right (ee j))))
        rcases (hp j).2 with h | h
        · rw [h.1,h.2]
        · rw [h.1,h.2]
          exact hf _ _ _
      _ = _ := e.prod_comp (fun k => f k (Z (t (left k))) (Z (t (right k))))
  refine (Finset.sum_congr rfl (fun t _ => show _ = g (perm t) from ?_)).trans (perm.sum_comp g)
  have hr' : v 0 = s := hr
  have hcomp : (t ∘ v) ∘ v.symm = t := by funext j; simp
  have hinj : Function.Injective (t ∘ v) ↔ Function.Injective t := by
    constructor
    · intro h x y hxy
      have h' : (t ∘ v) (v.symm x) = (t ∘ v) (v.symm y) := by simpa using hxy
      exact v.symm.injective (h h')
    · exact fun h => h.comp v.injective
  unfold g
  have hperm : perm t = t ∘ v := rfl
  rw [hperm]
  change (if t s = i then _ else 0) =
    (if (t ∘ v) 0 = i then w ((t ∘ v) ∘ v.symm) * _ else 0)
  simp only [hcomp,Function.comp_apply,hr',coarseTupleValue,hinj]
  by_cases ht : t s = i <;> by_cases hti : Function.Injective t <;>
    simp [ht,hti,signedTreeTest,hh]


end ChaosF.S7
