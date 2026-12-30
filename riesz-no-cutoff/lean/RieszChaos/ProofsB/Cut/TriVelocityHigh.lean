module

public import RieszChaos.ProofsB.Cut.TriVelocityCover

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The saturation threshold is no smaller than the reciprocal sample
size in either scale row. -/
theorem cut_tri_theta_scale {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) * predictionTheta row N (signB row N) := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hp := predictionP_pos hrow
  have he : -1 ≤ (-(row.b : ℝ) - -(row.h : ℝ)) * (1 / (1 + predictionP row)) := by
    rcases hrow with rfl | rfl <;> norm_num [predictionP, scalesRowSubcritical, scalesRowCoulomb]
  have hθ : (N : ℝ) ^ (-1 : ℝ) ≤ predictionTheta row N (signB row N) := by
    unfold predictionTheta signB signH lengthScale
    rw [← Real.rpow_sub hN0, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 he
  have h := mul_le_mul_of_nonneg_left hθ hN0.le
  rwa [Real.rpow_neg_one, mul_inv_cancel₀ hN0.ne'] at h

/-- Above unit relative speed the switch radius is bounded by a constant
times its base scale, independent of the speed cutoff. -/
theorem cut_tri_radius_high_speed {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {W : Pos} (hW : 1 ≤ ‖W‖) :
    predictionRadius row N (signB row N) W ≤ signB row N * (2 : ℝ) ^ predictionP row := by
  have hρ : (1 / 2 : ℝ) ≤ predictionRho row N (signB row N) W := by
    unfold predictionRho
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    rw [le_div_iff₀ (by positivity : 0 < 1 + ‖W‖ ^ 2)]
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hW 2
    nlinarith only [hsq, sq_nonneg (predictionTheta row N (signB row N))]
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hρ
    (neg_nonpos.mpr (predictionP_pos hrow).le)
  calc
    _ ≤ signB row N * (1 / 2 : ℝ) ^ (-predictionP row) :=
      mul_le_mul_of_nonneg_left h (signB_pos row hN).le
    _ = _ := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

/-- The part of the triangle tube above unit velocity pays exactly the
length of the velocity truncation, with a bounded switch radius. -/
theorem cut_tri_dynamic_tube_high {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (D : Pos) {A L V : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    let b := signB row N
    volume.real {W : Pos | 1 ≤ ‖W‖ ∧ ‖W‖ ≤ V ∧
      ∃ t : ℝ, ‖W + t • D‖ ≤ A + L * predictionRadius row N b W} ≤
      800 * (A + L * (b * (2 : ℝ) ^ predictionP row)) ^ 2 * V := by
  intro b
  let R := A + L * (b * (2 : ℝ) ^ predictionP row)
  have hR : 0 < R := by dsimp [R]; positivity [signB_pos row hN]
  let F := {W : Pos | ‖W‖ ≤ V ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ R}
  have hsub : {W : Pos | 1 ≤ ‖W‖ ∧ ‖W‖ ≤ V ∧
      ∃ t : ℝ, ‖W + t • D‖ ≤ A + L * predictionRadius row N b W} ⊆ F := by
    rintro W ⟨hW,hWV,t,ht⟩
    exact ⟨hWV,t,ht.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (cut_tri_radius_high_speed hrow hN hW) hL))⟩
  have hF : volume F ≠ ⊤ := by
    have hball : F ⊆ Metric.closedBall (0 : Pos) V := by
      intro W hW
      simpa [Metric.mem_closedBall] using hW.1
    exact ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
  exact (measureReal_mono hsub hF).trans (cut_tri_clipped_tube_quadratic D hR hV)

end RieszChaos.ProofsB
