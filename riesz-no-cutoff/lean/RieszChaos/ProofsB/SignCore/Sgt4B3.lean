module

public import RieszChaos.ProofsB.SignCore.Sgt4B2
public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S3.GoodBounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The ball integral for a positive exponent `d`. -/
theorem sgt4b_ball_pos (d : ℝ) (hd : 0 < d) {l R : ℝ} (hl : 0 < l) (hR : 0 ≤ R) :
    ∫⁻ y in closedBall (0 : Pos) R, ENNReal.ofReal (1 + (l + ‖y‖) ^ (-3 + d)) ≤
      ENNReal.ofReal ((3 * volume.real (ball (0 : Pos) 1)) *
        (R ^ 3 / 3 + (l + R) ^ d / d)) := by
  refine (sgt4b_ball_core d hl hR).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [sgt4b_int_pow l R d hl hR hd]

/-- The ball integral for the exponent `d = 0`. -/
theorem sgt4b_ball_zero {l R : ℝ} (hl : 0 < l) (hR : 0 ≤ R) :
    ∫⁻ y in closedBall (0 : Pos) R, ENNReal.ofReal (1 + (l + ‖y‖) ^ (-3 + (0 : ℝ))) ≤
      ENNReal.ofReal ((3 * volume.real (ball (0 : Pos) 1)) *
        (R ^ 3 / 3 + Real.log ((l + R) / l))) := by
  refine (sgt4b_ball_core 0 hl hR).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : ∫ y in (0 : ℝ)..R, (l + y) ^ ((0 : ℝ) - 1) = ∫ y in (0 : ℝ)..R, (l + y)⁻¹ := by
    simp only [show ((0 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one]
  rw [h, sgt4b_int_inv l R hl hR]

/-- The majorant `predictionM` is bounded by `1 + (l + |Y|)^(-3+d)` when the prediction
radius is at least `l`. -/
theorem sgt4b_M_le (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {l lval : ℝ} (hl : 0 < l) (hlv : l ≤ lval) (hlh : lval ≤ signH row N) (Y W : Pos)
    (hd : (row.d : ℝ) < 1) :
    predictionM row N lval Y W ≤ 1 + (l + ‖Y‖) ^ (-3 + (row.d : ℝ)) := by
  unfold predictionM
  have hR : lval ≤ predictionRadius row N lval W :=
    predictionRadius_ge_lval_of_row row hrow hN (lt_of_lt_of_le hl hlv) hlh W
  have hbase : 0 < l + ‖Y‖ := by positivity
  have hle : l + ‖Y‖ ≤ predictionRadius row N lval W + ‖Y‖ := by linarith
  have hz : -3 + (row.d : ℝ) ≤ 0 := by linarith
  have := Real.rpow_le_rpow_of_nonpos hbase hle hz
  linarith

end RieszChaos.ProofsB
