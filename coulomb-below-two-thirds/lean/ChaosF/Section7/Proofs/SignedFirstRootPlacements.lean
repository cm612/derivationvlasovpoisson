module
public import ChaosF.Section7.Proofs.SignedLinearListFromTuples
public import ChaosF.Section7.Proofs.SignedLocalCutPlacement

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- First visit–suffix placement, rooted at the first or the third mark.
The suffix orientation is reversed only in the third-root enumeration,
so the retained receiver is still the original centre. -/
theorem signed_first_root_placements {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (J : Fin N → ℝ) :
    let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
    let a := fun (t : Fin 3 → Fin N) =>
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
    let b := fun (t : Fin 3 → Fin N) =>
      signedRetainedEdge (F:=F) L A Z S .suffix (t 1) (t 0)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 1) (t 2)
    (∑ t∈I, a t*(J (t 0)+J (t 2))) =
      (∑ t∈I, a t*J (t 0))+(∑ t∈I, b t*J (t 0)) := by
  classical
  let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let a := fun (t : Fin 3 → Fin N) =>
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
  let b := fun (t : Fin 3 → Fin N) =>
      signedRetainedEdge (F:=F) L A Z S .suffix (t 1) (t 0)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 1) (t 2)
  change (∑ t∈I, a t*(J (t 0)+J (t 2))) =
      (∑ t∈I, a t*J (t 0))+(∑ t∈I, b t*J (t 0))
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective (![2,0,1] : Fin 3 → Fin 3) (by decide)
  let v : (Fin 3→Fin N) ≃ (Fin 3→Fin N) :=
    { toFun := fun t => t ∘ e
      invFun := fun t => t ∘ e.symm
      left_inv := by intro t; funext j; simp
      right_inv := by intro t; funext j; simp }
  have hinj (t : Fin 3→Fin N) : Function.Injective (v t) ↔ Function.Injective t := by
    constructor
    · intro h x y hxy
      have hh : (v t) (e.symm x)=(v t) (e.symm y) := by simpa [v,Function.comp_apply] using hxy
      exact e.symm.injective (h hh)
    · exact fun h => h.comp e.injective
  let f := fun t => if Function.Injective t then b t*J (t 0) else 0
  unfold I
  simp only [Finset.sum_filter]
  calc
    _ = ∑ t, f (v t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold f
      by_cases h : Function.Injective t
      · simp only [if_pos h,if_pos ((hinj t).mpr h)]
        have he (i : Fin 3) : v t i = t (e i) := rfl
        simp only [a,b,he]
        have h0 : e 0=2 := rfl
        have h1 : e 1=0 := rfl
        have h2 : e 2=1 := rfl
        rw [h0,h1,h2]
        ring
      · simp only [if_neg h,if_neg (fun hh => h ((hinj t).mp hh))]
    _ = _ := v.sum_comp f

end ChaosF.S7
