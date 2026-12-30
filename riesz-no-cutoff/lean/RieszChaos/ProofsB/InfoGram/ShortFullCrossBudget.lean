module

public import RieszChaos.ProofsB.Dense.RetainedMatrixParts
public import RieszChaos.ProofsB.Dense.PositiveCompression

/-! # A full-population Fisher gap needs only the cross entries -/

@[expose] public section
namespace RieszChaos.ProofsB
open Matrix Set RieszChaos.Proofs

/-- Unlike the positive-part estimate for a thinned observation, the
full Fisher norm needs no diagonal budget. Retained cross entries and
a vanishing comparison error suffice. -/
theorem fixed_short_full_cross_budget {n k : ℕ}
    (X : Mat n) (Y : Mat k) (e : Fin k ↪ Fin n) (side : Fin k→Bool)
    {S E : ℝ} (hCross : S ≤ matrixHSSq (denseOffDiag Y side))
    (hError : matrixHSSq (X.submatrix e e-Y) ≤ E) :
    S/2-E ≤ matrixHSSq X := by
  let Z := X.submatrix e e
  have h₁ : matrixHSSq (denseOffDiag Z side) ≤ matrixHSSq Z := by
    unfold matrixHSSq
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : side i=side j
    · simpa only [denseOffDiag,h,if_true,zero_pow (by decide : (2:ℕ)≠0)] using sq_nonneg (Z i j)
    · simp only [denseOffDiag,h,if_false,le_refl]
  have h₂ : matrixHSSq (denseOffDiag Y side) ≤
      2*(matrixHSSq (denseOffDiag Z side)+matrixHSSq (Z-Y)) := by
    unfold matrixHSSq
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : side i=side j
    · rw [show denseOffDiag Y side i j=0 from if_pos h,
          show denseOffDiag Z side i j=0 from if_pos h,zero_pow (by decide : (2:ℕ)≠0),zero_add]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    · simp only [denseOffDiag,if_neg h,Matrix.sub_apply]
      nlinarith [sq_nonneg (2*Z i j-Y i j)]
  have htotal := dense_hs_compression e X
  linarith

end RieszChaos.ProofsB
