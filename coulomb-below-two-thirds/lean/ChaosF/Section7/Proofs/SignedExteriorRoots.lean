module
public import ChaosF.Section7.Proofs.SignedExteriorListFromTuples
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- Parent-before-child orders of both exterior orientations, with
the directed suffix and full edges kept intact. -/
def signedExteriorRoot (v : Bool) : Fin 5 := if v then 4 else 0
def signedExteriorParent (a v : Bool) : Fin 4 → Fin 5 :=
  if v then ![0,1,(if a then 2 else 1),3] else ![0,(if a then 1 else 0),2,0]
def signedExteriorKind (v : Bool) : Fin 4 → SignedEdgeKind :=
  if v then ![.suffix,.visit,.full,.visit] else ![.visit,.full,.visit,.suffix]
def signedExteriorSwap (v : Bool) : Fin 4 → Bool := ![v,false,false,false]

theorem signed_exterior_parent_order (a v : Bool) (j : Fin 4) :
    (signedExteriorParent a v j).val < j.val+1 := by
  cases a <;> cases v <;> fin_cases j <;> decide

noncomputable def signedExteriorWeight {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (a v : Bool) (t : Fin 5 → Fin N) : ℝ :=
  ∏ j : Fin 4, if signedExteriorSwap v j then
    signedRetainedEdge (F:=F) L A Z S (signedExteriorKind v j) (t j.succ) (t (signedExteriorParent a v j))
  else signedRetainedEdge (F:=F) L A Z S (signedExteriorKind v j) (t (signedExteriorParent a v j)) (t j.succ)

noncomputable def signedExteriorPerm (v : Bool) : Fin 5 ≃ Fin 5 :=
  if v then Equiv.ofBijective (![4,0,1,2,3] : Fin 5 → Fin 5) (by decide) else Equiv.refl _

theorem signed_exterior_perm_zero (v : Bool) : signedExteriorPerm v 0=signedExteriorRoot v := by
  cases v <;> decide

theorem signed_exterior_weight_perm {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (a v : Bool) (t : Fin 5 → Fin N) :
    signedExteriorWeight (F:=F) L A Z S a v (t ∘ signedExteriorPerm v) =
      signedExteriorBase (F:=F) L A Z S a t := by
  unfold signedExteriorWeight signedExteriorBase
  simp only [Fin.prod_univ_four,Function.comp_apply]
  let J := signedRetainedEdge (F:=F) L A Z S .visit
  let H := signedRetainedEdge (F:=F) L A Z S .suffix
  let B := signedRetainedEdge (F:=F) L A Z S .full
  cases v <;> cases a
  · change J (t 0) (t 1)*B (t 0) (t 2)*J (t 2) (t 3)*H (t 0) (t 4) =
        J (t 0) (t 1)*J (t 2) (t 3)*H (t 0) (t 4)*B (t 0) (t 2)
    ring
  · change J (t 0) (t 1)*B (t 1) (t 2)*J (t 2) (t 3)*H (t 0) (t 4) =
        J (t 0) (t 1)*J (t 2) (t 3)*H (t 0) (t 4)*B (t 1) (t 2)
    ring
  · change H (t 0) (t 4)*J (t 0) (t 1)*B (t 0) (t 2)*J (t 2) (t 3) =
        J (t 0) (t 1)*J (t 2) (t 3)*H (t 0) (t 4)*B (t 0) (t 2)
    ring
  · change H (t 0) (t 4)*J (t 0) (t 1)*B (t 1) (t 2)*J (t 2) (t 3) =
        J (t 0) (t 1)*J (t 2) (t 3)*H (t 0) (t 4)*B (t 1) (t 2)
    ring

/-- Re-rooting preserves the full set of labels (and hence both the
repeated-source set and its complement). -/
theorem signed_exterior_reindex {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (a v : Bool) (J : Fin N → Finset (Fin N) → ℝ) :
    let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
    (∑ t∈I, signedExteriorBase (F:=F) L A Z S a t*
        J (t (signedExteriorRoot v)) (Finset.univ.image t)) =
      ∑ t∈I, signedExteriorWeight (F:=F) L A Z S a v t*J (t 0) (Finset.univ.image t) := by
  classical
  let e := signedExteriorPerm v
  let E : (Fin 5→Fin N) ≃ (Fin 5→Fin N) :=
    {toFun := fun t => t ∘ e, invFun := fun t => t ∘ e.symm,
      left_inv := by intro t; funext i; simp,
      right_inv := by intro t; funext i; simp}
  have hE (t : Fin 5→Fin N) : E t=t ∘ e := rfl
  have hinj (t : Fin 5→Fin N) : Function.Injective (E t) ↔ Function.Injective t := by
    rw [hE]
    constructor
    · intro hv x y hxy
      apply e.symm.injective
      apply hv
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hxy
    · exact fun h => h.comp e.injective
  have him (t : Fin 5→Fin N) : Finset.univ.image (E t)=Finset.univ.image t := by
    ext x
    simp only [hE,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨e i,hi⟩
    · rintro ⟨i,hi⟩; exact ⟨e.symm i,by simpa only [Equiv.apply_symm_apply] using hi⟩
  dsimp only
  simp only [Finset.sum_filter]
  let f := fun t : Fin 5→Fin N => if Function.Injective t then
    signedExteriorWeight (F:=F) L A Z S a v t*J (t 0) (Finset.univ.image t) else 0
  calc
    _ = ∑ t, f (E t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold f
      by_cases ht : Function.Injective t
      · have ht' := (hinj t).mpr ht
        have he0 : e 0=signedExteriorRoot v := signed_exterior_perm_zero v
        rw [if_pos ht,if_pos ht',him,hE,signed_exterior_weight_perm]
        simp only [Function.comp_apply,he0]
      · have ht' := fun hk => ht ((hinj t).mp hk)
        simp only [if_neg ht,if_neg ht']
    _ = _ := E.sum_comp f

end ChaosF.S7
