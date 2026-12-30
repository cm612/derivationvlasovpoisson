module

public import RieszChaos.ProofsB.Cut.TriRetainedFull
public import RieszChaos.ProofsB.Cut.TriVisitSlice

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

noncomputable def cut_forest_speed (r : ScalesRow) (N : ℕ) (V : ℝ) (W : Pos) : ℝ≥0∞ :=
  if ‖W‖ ≤ V then ENNReal.ofReal ((1 + ‖W‖) *
    predictionRho r N (signB r N) W ^ (-2 * predictionP r)) else 0

noncomputable def cut_forest_speed_cost (r : ScalesRow) (V : ℝ) (κ L : ℝ≥0∞) : ℝ≥0∞ :=
  let p := predictionP r
  let C := 3 * volume.real (Metric.ball (0 : Pos) 1) *
    (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
  κ * ENNReal.ofReal (2 * C) + ENNReal.ofReal ((1 + V) * ((2:ℝ)^p)^2) * L

theorem cut_forest_speed_meas (r : ScalesRow) (N : ℕ) (V : ℝ) :
    Measurable (cut_forest_speed r N V) := by
  have hρ : Continuous (fun W : Pos => predictionRho r N (signB r N) W) := by
    simpa only [s2_predictionRho_eq_s2RhoR] using
      cut_tri_saturated_speed_continuous (predictionTheta r N (signB r N))
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (((measurable_const.add measurable_norm).mul (hρ.measurable.pow_const _))).ennreal_ofReal
    measurable_const

theorem cut_forest_speed_integral {r : ScalesRow} (hr : IsSignScaleRow r)
    {N : ℕ} (hN : 1 ≤ N) (ν : Measure Pos) {κ : ℝ≥0∞}
    (hν : ν ≤ κ • (volume : Measure Pos)) {V : ℝ} (hV : 0 ≤ V) (u : Pos) :
    (∫⁻ v, cut_forest_speed r N V (u-v) ∂ν) ≤ cut_forest_speed_cost r V κ (ν univ) := by
  let e := subLeftEquiv u
  have he := measurePreserving_subLeftEquiv u
  have hν' : Measure.map e ν ≤ κ • (volume : Measure Pos) := by
    have h := Measure.map_mono hν he.measurable
    rw [Measure.map_smul _ he.measurable.aemeasurable,he.map_eq] at h
    exact h
  have hu : Measure.map e ν univ = ν univ := by
    rw [Measure.map_apply he.measurable MeasurableSet.univ,preimage_univ]
  have H := cut_tri_retained_full hr hN (Measure.map e ν) hν' hV
    (show (0:ℝ) ≤ 1 by norm_num) (le_refl 0)
  rw [hu] at H
  change (∫⁻ v, cut_forest_speed r N V (e v) ∂ν) ≤ _
  rw [← lintegral_map (cut_forest_speed_meas r N V) he.measurable]
  simpa only [cut_forest_speed,cut_forest_speed_cost,zero_mul,mul_zero,add_zero,
    mul_one,ENNReal.ofReal_zero] using H

end RieszChaos.ProofsB
