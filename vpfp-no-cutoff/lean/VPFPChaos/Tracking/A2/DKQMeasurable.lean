module

public import VPFPChaos.Tracking.A2.L2Extension

/-!
# A2: measurability of `DK_a * Q` for square-integrable measurable fields

Smooth compactly supported fields are dense in `L²`; along a sequence of smooth
approximants converging in `L²`, `DK_a *` converges pointwise by the `L²` kernel
Cauchy–Schwarz estimate.  A pointwise limit of continuous functions into `ℝ³` is
measurable.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

lemma trkA2_DKQ_measurable_of_L2 {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) :
    Measurable (trkA2_DKQ φ a Q) := by
  have hex : ∀ n : ℕ, ∃ h : Pos → Pos, ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      Integrable (fun z : Pos => ‖Q z - h z‖ ^ 2) (volume : Measure Pos) ∧
      (∫ z : Pos, ‖Q z - h z‖ ^ 2) ≤ 1 / ((n : ℝ) + 1) := fun n =>
    trkA2_exists_smooth_close hφ hQm hQ2 (1 / ((n : ℝ) + 1)) (by positivity)
  choose hn hhn_cd hhn_cs hQhn_int hQhn_le using hex
  have hhn_meas : ∀ n : ℕ, Measurable (hn n) :=
    fun n => (hhn_cd n).continuous.measurable
  have hhn2 : ∀ n : ℕ, Integrable (fun z : Pos => ‖hn n z‖ ^ 2)
      (volume : Measure Pos) := fun n =>
    trkA2_integrable_norm_sq_of_cont_compact (hhn_cd n).continuous (hhn_cs n)
  have hDtend : Tendsto (fun n : ℕ => ∫ z : Pos, ‖Q z - hn n z‖ ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
    · intro n
      exact integral_nonneg fun z => sq_nonneg _
    · intro n
      exact hQhn_le n
  have hsqrt_tend : Tendsto (fun n : ℕ => Real.sqrt (∫ z : Pos, ‖Q z - hn n z‖ ^ 2))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hDtend
    simpa [Function.comp_def, Real.sqrt_zero] using h
  have hT_diff : ∀ y : Pos,
      Tendsto (fun n : ℕ => trkA2_DKQ φ a (hn n) y) atTop (𝓝 (trkA2_DKQ φ a Q y)) := by
    intro y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper_tend : Tendsto (fun n : ℕ =>
        Real.sqrt (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ 2) *
          Real.sqrt (∫ z : Pos, ‖Q z - hn n z‖ ^ 2)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds
        (x := Real.sqrt (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ 2))).mul hsqrt_tend
      simpa using h
    have hnorm_tend : Tendsto (fun n : ℕ =>
        ‖trkA2_DKQ φ a (hn n) y - trkA2_DKQ φ a Q y‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hupper_tend ?_ ?_
      · intro n
        exact norm_nonneg _
      · intro n
        dsimp only
        rw [norm_sub_rev]
        exact trkA2_DKQ_diff_bound hφ ha hQm (hhn_meas n) hQ2 (hhn2 n)
          (hQhn_int n) y
    exact hnorm_tend
  have hmeas_cont : ∀ n : ℕ, Measurable (trkA2_DKQ φ a (hn n)) := fun n =>
    (trkA2_DKQ_continuous hφ ha (hhn_cd n) (hhn_cs n)).measurable
  exact measurable_of_tendsto_metrizable hmeas_cont (tendsto_pi_nhds.mpr hT_diff)

end VPFPChaos.Tracking.A2
