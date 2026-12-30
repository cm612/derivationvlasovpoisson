module

public import RieszChaos.ProofsB.Cut.TriRetainedHigh

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Complete scalar velocity comparison for the mixed row under a bounded
retained velocity measure, with the high-speed part paid by its total mass. -/
theorem cut_tri_retained_full {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (ν : Measure Pos) {κ : ℝ≥0∞}
    (hν : ν ≤ κ • (volume : Measure Pos)) {V Q D : ℝ} (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    let p := predictionP row
    let b := signB row N
    let θ := predictionTheta row N b
    let C₂ := 3 * volume.real (Metric.ball (0 : Pos) 1) *
      (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
    let C₄ := (2 : ℝ) ^ (4 * p) * (3 * volume.real (Metric.ball (0 : Pos) 1) *
      (1 / 3 + 1 / (4 * p - 3)))
    let f := fun W => predictionRho row N b W ^ (-2 * p)
    (∫⁻ W : Pos, if ‖W‖ ≤ V then ENNReal.ofReal ((1 + ‖W‖) * f W * (Q + D * f W)) else 0 ∂ν) ≤
      κ * (ENNReal.ofReal (2 * Q * C₂) + ENNReal.ofReal (2 * D * C₄ * θ ^ (3 - 4 * p))) +
      ENNReal.ofReal ((1 + V) * ((2 : ℝ)^p)^2 * (Q + D * ((2 : ℝ)^p)^2)) * ν univ := by
  intro p b θ C₂ C₄ f
  let S := Metric.closedBall (0 : Pos) 1
  let g := fun W => ENNReal.ofReal ((1 + ‖W‖) * f W * (Q + D * f W))
  let B := ENNReal.ofReal ((1 + V) * ((2 : ℝ)^p)^2 * (Q + D * ((2 : ℝ)^p)^2))
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hρ : Continuous (fun W : Pos => predictionRho row N b W) := by
    simpa only [s2_predictionRho_eq_s2RhoR] using cut_tri_saturated_speed_continuous θ
  have hθ : 0 < θ := predictionTheta_pos row hN (signB_pos row hN)
  have hfm : Measurable f := (hρ.rpow_const (fun W => Or.inl (hθ.trans_le
    (predictionTheta_le_predictionRho hrow hN W)).ne')).measurable
  have hgm : Measurable g := (((measurable_const.add measurable_norm).mul hfm).mul
    (measurable_const.add (measurable_const.mul hfm))).ennreal_ofReal
  calc
    _ ≤ ∫⁻ W, S.indicator g W + B ∂ν := by
      apply lintegral_mono
      intro W
      change (if ‖W‖ ≤ V then g W else 0) ≤ S.indicator g W + B
      by_cases hWV : ‖W‖ ≤ V
      · rw [if_pos hWV]
        by_cases hW : W ∈ S
        · rw [indicator_of_mem hW]
          exact le_self_add
        · rw [indicator_of_notMem hW, zero_add]
          have hW' : 1 ≤ ‖W‖ := le_of_lt (lt_of_not_ge (by simpa [S, Metric.mem_closedBall] using hW))
          exact ENNReal.ofReal_le_ofReal (cut_tri_retained_high hrow hN W hW' hWV hQ hD)
      · rw [if_neg hWV]
        exact zero_le
    _ = (∫⁻ W, S.indicator g W ∂ν) + B * ν univ := by
      rw [lintegral_add_left (hgm.indicator hS), lintegral_const]
    _ ≤ (∫⁻ W, S.indicator g W ∂(κ • (volume : Measure Pos))) + B * ν univ :=
      add_le_add (lintegral_mono' hν le_rfl) le_rfl
    _ ≤ _ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator hS]
      refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
      dsimp [g,f]
      simp only [s2_predictionRho_eq_s2RhoR]
      exact cut_tri_retained_weight hθ (predictionTheta_le_one hrow hN)
        (predictionP_one_le hrow) (predictionP_two_mul_lt_three hrow) hQ hD

end RieszChaos.ProofsB
