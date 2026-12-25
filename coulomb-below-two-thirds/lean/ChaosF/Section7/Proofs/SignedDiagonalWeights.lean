module
public import ChaosF.Section7.Proofs.SignedDiagonalPhysicalNear

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- The two rooted orientations of the diagonal contribution to the
second signed list. The directed suffix weight is squared, not duplicated
as an independent source. -/
noncomputable def signedDiagonalWeight {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (rev : Bool) (t : Fin 3 → Fin N) : ℝ :=
  ∏ j : Fin 2, if signedFirstSwap rev j then
    signedRetainedEdge (F:=F) L A Z S (signedDiagonalKind rev j) (t j.succ) (t (signedFirstParent rev j))
  else signedRetainedEdge (F:=F) L A Z S (signedDiagonalKind rev j) (t (signedFirstParent rev j)) (t j.succ)

theorem signed_diagonal_weight_false {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (t : Fin 3 → Fin N) :
    signedDiagonalWeight (F:=F) L A Z S false t =
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .diagonal (t 0) (t 2) := by
  unfold signedDiagonalWeight
  rw [Fin.prod_univ_two]
  rfl

theorem signed_diagonal_weight_true {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (t : Fin 3 → Fin N) :
    signedDiagonalWeight (F:=F) L A Z S true t =
      signedRetainedEdge (F:=F) L A Z S .diagonal (t 1) (t 0)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 1) (t 2) := by
  unfold signedDiagonalWeight
  rw [Fin.prod_univ_two]
  rfl

/-- Only the repeated-source mixed term may use the weaker (unsquared)
suffix weight, with the loss paid by the refined quadratic rates. -/
theorem signed_diagonal_weight_le_first {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (rev : Bool) (t : Fin 3 → Fin N) :
    0 ≤ signedDiagonalWeight (F:=F) L A Z S rev t ∧
      signedDiagonalWeight (F:=F) L A Z S rev t ≤ signedFirstWeight (F:=F) L A Z S rev t := by
  have hJ (i j) : 0 ≤ signedRetainedEdge (F:=F) L A Z S .visit i j := by
    unfold signedRetainedEdge signedVisitRow
    split_ifs <;> norm_num
  have hH (i j) :
      0 ≤ signedRetainedEdge (F:=F) L A Z S .diagonal i j ∧
      signedRetainedEdge (F:=F) L A Z S .diagonal i j ≤
        signedRetainedEdge (F:=F) L A Z S .suffix i j := by
    unfold signedRetainedEdge signedReceiverMask
    split_ifs
    · have hz : 0 ≤ Hw F L Z i j := signed_suffixH_nonneg F L (Z i) (Z j)
      have ho : Hw F L Z i j ≤ 1 := min_le_left _ _
      refine ⟨sq_nonneg _,?_⟩
      exact (pow_two _).le.trans (mul_le_of_le_one_right hz ho)
    · exact ⟨le_rfl,le_rfl⟩
  cases rev
  · rw [signed_first_weight_false,signed_diagonal_weight_false]
    exact ⟨mul_nonneg (hJ _ _) (hH _ _).1,mul_le_mul_of_nonneg_left (hH _ _).2 (hJ _ _)⟩
  · rw [signed_first_weight_true,signed_diagonal_weight_true]
    exact ⟨mul_nonneg (hH _ _).1 (hJ _ _),mul_le_mul_of_nonneg_right (hH _ _).2 (hJ _ _)⟩

end ChaosF.S7
