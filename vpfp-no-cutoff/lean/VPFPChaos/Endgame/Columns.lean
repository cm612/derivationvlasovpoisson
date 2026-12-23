module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Row and column bounds for the cost of deleting labels. -/

@[expose] public section

namespace VPFPChaos

/-- The squared sums of the retained columns are bounded by the number
of such columns times the square of the common row and column bound. -/
theorem deleted_columns {N : ℕ} (a : Fin N → Fin N → ℝ) (ha : ∀ i j, 0 ≤ a i j) {A : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ i, ∑ j, a i j ≤ A) (hcol : ∀ j, ∑ i, a i j ≤ A) (J : Finset (Fin N)) :
    ∑ i, (∑ j ∈ J, a i j) ^ 2 ≤ A ^ 2 * J.card := by
  classical
  have hJ (i : Fin N) : ∑ j ∈ J, a i j ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun j _ _ => ha i j)).trans (hrow i)
  calc
    _ ≤ ∑ i, A * ∑ j ∈ J, a i j := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hJ i) (Finset.sum_nonneg fun j _ => ha i j)
    _ = A * ∑ i, ∑ j ∈ J, a i j := by rw [Finset.mul_sum]
    _ = A * ∑ j ∈ J, ∑ i, a i j := by rw [Finset.sum_comm]
    _ ≤ A * ∑ _j ∈ J, A := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => hcol j) hA
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, pow_two]; ring

end VPFPChaos
