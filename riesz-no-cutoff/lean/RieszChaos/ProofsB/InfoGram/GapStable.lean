module

public import RieszChaos.ProofsB.InfoGram.ScaleSum

/-! # Preserve the Fisher gap under the propagator and mixture errors -/

@[expose] public section
namespace RieszChaos
open scoped BigOperators

/-- Squared Hilbert–Schmidt comparison in the actual (not orthonormalized)
score coordinates. No additional dimension factor appears when the analytic
remainder has already been compressed to the score frame. -/
theorem infoGram_gap_stable {ell : ℕ} (H J : Matrix (Fin ell) (Fin ell) ℝ)
    (G : ℝ) (hJ : G ≤ matrixHSSq J) (hErr : matrixHSSq (H-J) ≤ G/4) :
    G/4 ≤ matrixHSSq H := by
  have hsum (i : Fin ell) : ∑ j, (J i j)^2 ≤
      ∑ j, (2*(H i j)^2 + 2*((H-J) i j)^2) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [Matrix.sub_apply]
    nlinarith [sq_nonneg (2*H i j-J i j)]
  have h : matrixHSSq J ≤ 2*matrixHSSq H + 2*matrixHSSq (H-J) := by
    unfold matrixHSSq
    simpa only [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin ell))) => hsum i)
  linarith

/-- Two squared Hilbert–Schmidt errors are combined without a dimension loss. -/
theorem infoGram_gap_error_split {ell : ℕ} (H B J : Matrix (Fin ell) (Fin ell) ℝ)
    (R M : ℝ) (hR : matrixHSSq (B-J) ≤ R) (hM : matrixHSSq (H-B) ≤ M) :
    matrixHSSq (H-J) ≤ 2*(R+M) := by
  have hsum (i : Fin ell) : ∑ j, ((H-J) i j)^2 ≤
      ∑ j, (2*((B-J) i j)^2 + 2*((H-B) i j)^2) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    simp only [Matrix.sub_apply]
    nlinarith [sq_nonneg (H i j-2*B i j+J i j)]
  have h : matrixHSSq (H-J) ≤ 2*matrixHSSq (B-J) + 2*matrixHSSq (H-B) := by
    unfold matrixHSSq
    simpa only [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin ell))) => hsum i)
  linarith

end RieszChaos
