module

public import RieszChaos.ProofsB.Cut.TriVolume

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The tube bound remains quadratic in the radius when the tube is
wider than the clipping ball. -/
theorem cut_tri_clipped_tube_quadratic (D : Pos) {r U : ℝ} (hr : 0 < r) (hU : 0 ≤ U) :
    volume.real {W : Pos | ‖W‖ ≤ U ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ r} ≤
      800 * r ^ 2 * U := by
  by_cases h : r ≤ U
  · refine (cut_tri_clipped_tube_volume D hr hU).trans ?_
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg r)
    nlinarith only [hh]
  have hru : U ≤ r := le_of_lt (lt_of_not_ge h)
  have hsub : {W : Pos | ‖W‖ ≤ U ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ r} ⊆
      Metric.closedBall (0 : Pos) U := by
    rintro W ⟨hW, _⟩
    simpa [Metric.mem_closedBall] using hW
  have hsq := pow_le_pow_left₀ hU hru 2
  have hmul := mul_le_mul_of_nonneg_right hsq hU
  have hpos := mul_nonneg (sq_nonneg r) hU
  calc
    _ ≤ volume.real (Metric.closedBall (0 : Pos) U) :=
      measureReal_mono hsub measure_closedBall_lt_top.ne
    _ ≤ 10 * U ^ 3 := closedBall_volume_real_le 0 hU
    _ ≤ _ := by nlinarith only [hmul, hpos]

/-- The switch radius on a relative-velocity annulus. -/
theorem cut_tri_shell_radius {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (W : Pos) {U : ℝ} (hU : U ≤ 1)
    (hlo : U / 2 ≤ ‖W‖) (hhi : ‖W‖ ≤ U) :
    predictionRadius row N (signB row N) W ≤
      (signB row N * (4 : ℝ) ^ predictionP row) *
        (max U (predictionTheta row N (signB row N))) ^ (-predictionP row) := by
  let θ := predictionTheta row N (signB row N)
  let ρ := predictionRho row N (signB row N) W
  let p := predictionP row
  have hb := signB_pos row hN
  have hθ := predictionTheta_pos row hN hb
  have hθρ : θ ≤ ρ := predictionTheta_le_predictionRho hrow hN W
  have hU0 := (norm_nonneg W).trans hhi
  have hS : Real.sqrt (1 + U ^ 2) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    have hs : U ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hU0 hU 2
    exact ⟨by norm_num, by linarith⟩
  have hS0 : 0 < Real.sqrt (1 + U ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hUρ : U / 4 ≤ ρ := by
    calc
      _ = (U / 2) / 2 := by ring
      _ ≤ ‖W‖ / 2 := div_le_div_of_nonneg_right hlo (by norm_num)
      _ ≤ ‖W‖ / Real.sqrt (1 + U ^ 2) := div_le_div_of_nonneg_left (norm_nonneg W) hS0 hS
      _ ≤ _ := cut_tri_rho_lower row N W hhi
  have hM : max U θ / 4 ≤ ρ := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact max_le (by linarith) (by linarith [hθ.le])
  have hM0 : 0 < max U θ := hθ.trans_le (le_max_right _ _)
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hM0 (by norm_num)) hM
    (neg_nonpos.mpr (predictionP_pos hrow).le)
  change signB row N * ρ ^ (-p) ≤ (signB row N * (4 : ℝ) ^ p) * (max U θ) ^ (-p)
  calc
    _ ≤ signB row N * (max U θ / 4) ^ (-p) := mul_le_mul_of_nonneg_left hpow hb.le
    _ = _ := by
      rw [Real.div_rpow hM0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul]
      ring

end RieszChaos.ProofsB
