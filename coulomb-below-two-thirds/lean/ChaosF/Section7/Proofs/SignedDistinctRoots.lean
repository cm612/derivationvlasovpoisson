module
public import ChaosF.Section7.Proofs.SignedActualTupleKernels
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- Three actual orientations of the distinct-source square row.
Root index 0 is the original receiver; indices 1 and 2 root at
the two distinct free sources, preserving the directed suffix edges. -/
def signedDistinctRoot : Fin 3 → Fin 4 := ![0,2,3]
def signedDistinctParent (v : Fin 3) : Fin 3 → Fin 4 := if v=0 then ![0,0,0] else ![0,1,1]
def signedDistinctKind (v : Fin 3) : Fin 3 → SignedEdgeKind :=
  if v=0 then ![.visit,.suffix,.suffix] else ![.suffix,.visit,.suffix]
def signedDistinctSwap (v : Fin 3) : Fin 3 → Bool :=
  if v=0 then ![false,false,false] else ![true,false,false]

theorem signed_distinct_parent_order (v j : Fin 3) :
    (signedDistinctParent v j).val < j.val+1 := by
  fin_cases v <;> fin_cases j <;> decide

noncomputable def signedDistinctWeight {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (v : Fin 3) (t : Fin 4 → Fin N) : ℝ :=
  ∏ j : Fin 3, if signedDistinctSwap v j then
    signedRetainedEdge (F:=F) L A Z S (signedDistinctKind v j) (t j.succ) (t (signedDistinctParent v j))
  else signedRetainedEdge (F:=F) L A Z S (signedDistinctKind v j) (t (signedDistinctParent v j)) (t j.succ)

noncomputable def signedDistinctPerm (v : Fin 3) : Fin 4 ≃ Fin 4 :=
  if v=0 then Equiv.refl _ else if v=1 then
    Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide)
  else Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide)

theorem signed_distinct_perm_zero (v : Fin 3) : signedDistinctPerm v 0=signedDistinctRoot v := by
  fin_cases v <;> decide

theorem signed_distinct_weight_perm {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (v : Fin 3) (t : Fin 4 → Fin N) :
    signedDistinctWeight (F:=F) L A Z S v (t ∘ signedDistinctPerm v) =
      signedDistinctWeight (F:=F) L A Z S 0 t := by
  unfold signedDistinctWeight
  simp only [Fin.prod_univ_three,Function.comp_apply]
  fin_cases v
  · rfl
  · change
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3) =
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3)
    ring
  · change
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2) =
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3)
    ring

/-- Re-rooting preserves the full set of labels (and hence both the
repeated-source set and its complement). -/
theorem signed_distinct_reindex {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (v : Fin 3) (J : Fin N → Finset (Fin N) → ℝ) :
    let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
    (∑ t∈I, signedDistinctWeight (F:=F) L A Z S 0 t*
        J (t (signedDistinctRoot v)) (Finset.univ.image t)) =
      ∑ t∈I, signedDistinctWeight (F:=F) L A Z S v t*J (t 0) (Finset.univ.image t) := by
  classical
  let e := signedDistinctPerm v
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
    signedDistinctWeight (F:=F) L A Z S v t*J (t 0) (Finset.univ.image t) else 0
  calc
    _ = ∑ t, f (E t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold f
      by_cases ht : Function.Injective t
      · have ht' := (hinj t).mpr ht
        have he0 : e 0=signedDistinctRoot v := signed_distinct_perm_zero v
        rw [if_pos ht,if_pos ht',him,hE,signed_distinct_weight_perm]
        simp only [Function.comp_apply,he0]
      · have ht' := fun hk => ht ((hinj t).mp hk)
        simp only [if_neg ht,if_neg ht']
    _ = _ := E.sum_comp f

end ChaosF.S7
