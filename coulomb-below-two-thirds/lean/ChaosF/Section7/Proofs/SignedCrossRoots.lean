module
public import ChaosF.Section7.Proofs.SignedActualTupleKernels
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- The cross term connects the first endpoint of each pair.
Its two orientations preserve the original directed cross suffix. -/
def signedCrossRoot (v : Bool) : Fin 4 := if v then 2 else 0
def signedCrossParent : Fin 3 → Fin 4 := ![0,0,2]
def signedCrossKind : Fin 3 → SignedEdgeKind := ![.visit,.suffix,.visit]
def signedCrossSwap (v : Bool) : Fin 3 → Bool := ![false,v,false]

theorem signed_cross_parent_order (j : Fin 3) :
    (signedCrossParent j).val < j.val+1 := by
  fin_cases j <;> decide

noncomputable def signedCrossWeight {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (v : Bool) (t : Fin 4 → Fin N) : ℝ :=
  ∏ j : Fin 3, if signedCrossSwap v j then
    signedRetainedEdge (F:=F) L A Z S (signedCrossKind j) (t j.succ) (t (signedCrossParent j))
  else signedRetainedEdge (F:=F) L A Z S (signedCrossKind j) (t (signedCrossParent j)) (t j.succ)

noncomputable def signedCrossPerm (v : Bool) : Fin 4 ≃ Fin 4 :=
  if v then Equiv.ofBijective (![2,3,0,1] : Fin 4 → Fin 4) (by decide) else Equiv.refl _

theorem signed_cross_perm_zero (v : Bool) : signedCrossPerm v 0=signedCrossRoot v := by
  cases v <;> decide

theorem signed_cross_weight_perm {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (v : Bool) (t : Fin 4 → Fin N) :
    signedCrossWeight (F:=F) L A Z S v (t ∘ signedCrossPerm v) =
      signedCrossWeight (F:=F) L A Z S false t := by
  unfold signedCrossWeight
  simp only [Fin.prod_univ_three,Function.comp_apply]
  cases v
  · rfl
  · change
      signedRetainedEdge (F:=F) L A Z S .visit (t 2) (t 3)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1) =
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 2) (t 3)
    ring

/-- Re-rooting preserves the full set of labels (and hence both the
repeated-source set and its complement). -/
theorem signed_cross_reindex {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (v : Bool) (J : Fin N → Finset (Fin N) → ℝ) :
    let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
    (∑ t∈I, signedCrossWeight (F:=F) L A Z S false t*
        J (t (signedCrossRoot v)) (Finset.univ.image t)) =
      ∑ t∈I, signedCrossWeight (F:=F) L A Z S v t*J (t 0) (Finset.univ.image t) := by
  classical
  let e := signedCrossPerm v
  let E : (Fin 4→Fin N) ≃ (Fin 4→Fin N) :=
    {toFun := fun t => t ∘ e, invFun := fun t => t ∘ e.symm,
      left_inv := by intro t; funext i; simp,
      right_inv := by intro t; funext i; simp}
  have hE (t : Fin 4→Fin N) : E t=t ∘ e := rfl
  have hinj (t : Fin 4→Fin N) : Function.Injective (E t) ↔ Function.Injective t := by
    rw [hE]
    constructor
    · intro hv x y hxy
      apply e.symm.injective
      apply hv
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hxy
    · exact fun h => h.comp e.injective
  have him (t : Fin 4→Fin N) : Finset.univ.image (E t)=Finset.univ.image t := by
    ext x
    simp only [hE,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨e i,hi⟩
    · rintro ⟨i,hi⟩; exact ⟨e.symm i,by simpa only [Equiv.apply_symm_apply] using hi⟩
  dsimp only
  simp only [Finset.sum_filter]
  let f := fun t : Fin 4→Fin N => if Function.Injective t then
    signedCrossWeight (F:=F) L A Z S v t*J (t 0) (Finset.univ.image t) else 0
  calc
    _ = ∑ t, f (E t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold f
      by_cases ht : Function.Injective t
      · have ht' := (hinj t).mpr ht
        have he0 : e 0=signedCrossRoot v := signed_cross_perm_zero v
        rw [if_pos ht,if_pos ht',him,hE,signed_cross_weight_perm]
        simp only [Function.comp_apply,he0]
      · have ht' := fun hk => ht ((hinj t).mp hk)
        simp only [if_neg ht,if_neg ht']
    _ = _ := E.sum_comp f

end ChaosF.S7
