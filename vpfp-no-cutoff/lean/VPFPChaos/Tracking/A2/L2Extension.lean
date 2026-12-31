module

public import VPFPChaos.Tracking.A2.L2Measurable

/-!
# A2: extension of the uniform `L²` bound to measurable `L²` fields

This file assembles the density approximation and Fatou limit argument for the
measurable-field `L²` second Riesz estimate.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- **Uniform `L²` second Riesz bound for every measurable `L²` field**. -/
theorem trkA2_l2_bound_measurable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    ∀ Q : Pos → Pos, Measurable Q →
      trkA2_lp 2 (trkA2_DKQ φ a Q) ≤
        ENNReal.ofReal (4 * Real.pi) * trkA2_lp 2 Q := by
  intro Q hQm
  by_cases hQtop : trkA2_lp 2 Q = ⊤
  · rw [hQtop]
    have hpos : ENNReal.ofReal (4 * Real.pi) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      positivity
    rw [ENNReal.mul_top hpos]
    exact le_top
  · have hLQ_ne_top : (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ (2 : ℝ))) ≠ ⊤ := by
      intro htop
      apply hQtop
      unfold trkA2_lp
      rw [htop]
      exact ENNReal.rpow_eq_top_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)
    have hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos) := by
      have hconv : (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ 2)) ≠ ⊤ := by
        simpa [Real.rpow_two] using hLQ_ne_top
      have hmeas_sq : AEStronglyMeasurable (fun y : Pos => ‖Q y‖ ^ 2)
          (volume : Measure Pos) :=
        hQm.aestronglyMeasurable.norm.pow 2
      exact (lintegral_ofReal_ne_top_iff_integrable hmeas_sq
        (Filter.Eventually.of_forall fun y => sq_nonneg _)).mp hconv
    have hex : ∀ n : ℕ, ∃ h : Pos → Pos, ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
        Integrable (fun z : Pos => ‖Q z - h z‖ ^ 2) (volume : Measure Pos) ∧
        (∫ z : Pos, ‖Q z - h z‖ ^ 2) ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      exact trkA2_exists_smooth_close hφ hQm hQ2 (1 / ((n : ℝ) + 1)) (by positivity)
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
    have hE_tend := trkA2_eLpNorm_tend_of_diff_sq_tend hQm hQ2 hhn_meas hhn2
      hQhn_int hDtend
    -- squared `L²` norms converge
    have hlin_eq : ∀ F : Pos → Pos, AEStronglyMeasurable F (volume : Measure Pos) →
        (eLpNorm F 2 (volume : Measure Pos)) ^ 2 =
          ∫⁻ y : Pos, ENNReal.ofReal (‖F y‖ ^ (2 : ℝ)) := by
      intro F hFm
      rw [← trkA2_lp_eq_eLpNorm_two hFm, trkA2_lp_two_sq_eq_lintegral]
    have hhn_meas_ae : ∀ n : ℕ, AEStronglyMeasurable (hn n) (volume : Measure Pos) :=
      fun n => (hhn_meas n).aestronglyMeasurable
    have hpow_tend : Tendsto (fun n : ℕ => (eLpNorm (hn n) 2 (volume : Measure Pos)) ^ 2)
        atTop (𝓝 ((eLpNorm Q 2 (volume : Measure Pos)) ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto (eLpNorm Q 2 (volume : Measure Pos))).comp hE_tend
    have hL_tend : Tendsto (fun n : ℕ =>
        ∫⁻ y : Pos, ENNReal.ofReal (‖hn n y‖ ^ (2 : ℝ))) atTop
        (𝓝 (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ (2 : ℝ)))) := by
      have hpow_tend' : Tendsto (fun n : ℕ =>
          (eLpNorm (hn n) 2 (volume : Measure Pos)) ^ 2) atTop
          (𝓝 (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ (2 : ℝ)))) := by
        rw [hlin_eq Q hQm.aestronglyMeasurable] at hpow_tend
        exact hpow_tend
      refine hpow_tend'.congr' ?_
      filter_upwards with n
      exact hlin_eq (hn n) (hhn_meas_ae n)
    -- smooth bound squared
    have hsq_bound : ∀ n : ℕ,
        (∫⁻ y : Pos, ENNReal.ofReal (‖trkA2_DKQ φ a (hn n) y‖ ^ (2 : ℝ))) ≤
          ENNReal.ofReal (4 * Real.pi) ^ 2 *
            (∫⁻ y : Pos, ENNReal.ofReal (‖hn n y‖ ^ (2 : ℝ))) := by
      intro n
      have hbound := trkA2_l2_bound_smooth hφ ha (hhn_cd n) (hhn_cs n)
      rw [← trkA2_lp_two_sq_eq_lintegral (F := trkA2_DKQ φ a (hn n)),
        ← trkA2_lp_two_sq_eq_lintegral (F := hn n)]
      calc (trkA2_lp 2 (trkA2_DKQ φ a (hn n))) ^ 2
          ≤ (ENNReal.ofReal (4 * Real.pi) * trkA2_lp 2 (hn n)) ^ 2 :=
            pow_le_pow_left hbound 2
        _ = ENNReal.ofReal (4 * Real.pi) ^ 2 * (trkA2_lp 2 (hn n)) ^ 2 := by
            rw [mul_pow]
    -- pointwise convergence of the smoothed fields
    have hpointwise_tend : ∀ y : Pos,
        Tendsto (fun n : ℕ => trkA2_DKQ φ a (hn n) y) atTop
          (𝓝 (trkA2_DKQ φ a Q y)) := by
      intro y
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound_diff : ∀ n : ℕ,
          ‖trkA2_DKQ φ a Q y - trkA2_DKQ φ a (hn n) y‖ ≤
            Real.sqrt (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ 2) *
              Real.sqrt (∫ z : Pos, ‖Q z - hn n z‖ ^ 2) :=
        fun n => trkA2_DKQ_diff_bound hφ ha hQm (hhn_meas n) hQ2 (hhn2 n)
          (hQhn_int n) y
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
          exact hbound_diff n
      exact hnorm_tend
    let F : ℕ → Pos → ENNReal := fun n y =>
      ENNReal.ofReal (‖trkA2_DKQ φ a (hn n) y‖ ^ (2 : ℝ))
    let FQ : Pos → ENNReal := fun y =>
      ENNReal.ofReal (‖trkA2_DKQ φ a Q y‖ ^ (2 : ℝ))
    have hF_meas : ∀ n : ℕ, Measurable (F n) := by
      intro n
      have hcont_T : Continuous (trkA2_DKQ φ a (hn n)) :=
        trkA2_DKQ_continuous hφ ha (hhn_cd n) (hhn_cs n)
      have hcont : Continuous (fun y : Pos =>
          ENNReal.ofReal (‖trkA2_DKQ φ a (hn n) y‖ ^ (2 : ℝ))) :=
        ENNReal.continuous_ofReal.comp
          ((hcont_T.norm.rpow_const (fun _ => Or.inr (by norm_num))))
      exact hcont.measurable
    have hliminf_point : ∀ y : Pos, liminf (fun n : ℕ => F n y) atTop = FQ y := by
      intro y
      refine Filter.Tendsto.liminf_eq ?_
      have hnorm_cont : Continuous (fun v : Pos =>
          ENNReal.ofReal (‖v‖ ^ (2 : ℝ))) :=
        ENNReal.continuous_ofReal.comp
          (continuous_norm.rpow_const (fun _ => Or.inr (by norm_num)))
      exact hnorm_cont.continuousAt.tendsto.comp (hpointwise_tend y)
    have hfatou := lintegral_liminf_le (μ := (volume : Measure Pos)) (u := atTop)
      (f := fun n y => F n y) hF_meas
    have hfatou' : (∫⁻ y : Pos, FQ y) ≤
        liminf (fun n : ℕ => ∫⁻ y : Pos, F n y) atTop := by
      have hleft : (∫⁻ y : Pos, FQ y) =
          ∫⁻ y : Pos, liminf (fun n : ℕ => F n y) atTop := by
        refine lintegral_congr fun y => ?_
        exact (hliminf_point y).symm
      rw [hleft]
      exact hfatou
    -- the upper `liminf` bound
    have hconst_tend : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (4 * Real.pi) ^ 2 *
          (∫⁻ y : Pos, ENNReal.ofReal (‖hn n y‖ ^ (2 : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal (4 * Real.pi) ^ 2 *
          (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ (2 : ℝ))))) :=
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 * Real.pi) ^ 2) hL_tend
        (Or.inr (by finiteness))
    have hliminf_le : liminf (fun n : ℕ => ∫⁻ y : Pos, F n y) atTop ≤
        ENNReal.ofReal (4 * Real.pi) ^ 2 *
          (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ (2 : ℝ))) := by
      have h1 : liminf (fun n : ℕ => ∫⁻ y : Pos, F n y) atTop ≤
          liminf (fun n : ℕ => ENNReal.ofReal (4 * Real.pi) ^ 2 *
            (∫⁻ y : Pos, ENNReal.ofReal (‖hn n y‖ ^ (2 : ℝ)))) atTop :=
        Filter.liminf_le_liminf (f := atTop)
          (u := fun n : ℕ => ENNReal.ofReal (4 * Real.pi) ^ 2 *
            (∫⁻ y : Pos, ENNReal.ofReal (‖hn n y‖ ^ (2 : ℝ))))
          (v := fun n : ℕ => ∫⁻ y : Pos, F n y)
          (Filter.Eventually.of_forall fun n => hsq_bound n)
      rwa [hconst_tend.liminf_eq] at h1
    have hL_TQ_le : (∫⁻ y : Pos, FQ y) ≤
        ENNReal.ofReal (4 * Real.pi) ^ 2 *
          (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ (2 : ℝ))) :=
      hfatou'.trans hliminf_le
    -- take square roots
    have hrpow_le := ENNReal.rpow_le_rpow hL_TQ_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hbase : (ENNReal.ofReal (4 * Real.pi) ^ 2) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (4 * Real.pi) := by
      rw [show ENNReal.ofReal (4 * Real.pi) ^ 2 =
          ENNReal.ofReal ((4 * Real.pi) ^ 2) from
        (ENNReal.ofReal_pow (by positivity) 2).symm]
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hfinal : (∫⁻ y : Pos, FQ y) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (4 * Real.pi) *
          (∫⁻ y : Pos, ENNReal.ofReal (‖Q y‖ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
      refine hrpow_le.trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [hbase]
    simpa [trkA2_lp, FQ] using hfinal

end VPFPChaos.Tracking.A2
