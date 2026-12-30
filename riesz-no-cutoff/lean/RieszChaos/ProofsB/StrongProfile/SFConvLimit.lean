module

public import RieszChaos.ProofsB.StrongProfile.SFConvKernel
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Passage to the limit for the Riesz convolution

Uniform convergence of the regularised convolutions `spRegConv α R ρ` and
their derivatives to `spConv α ρ` and `spConvDeriv α ρ` as `R → 0⁺`, and
the resulting `C¹` regularity theorem for continuous Gaussian-decaying
densities.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- The sequence `R_n = 1 / (n + 1)` tending to zero. -/
noncomputable def spEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma spEps_pos (n : ℕ) : 0 < spEps n := by
  unfold spEps; positivity

lemma spEps_tendsto_zero : Tendsto spEps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma spEps_rpow_tendsto_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (3 * spEps n) ^ p) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n : ℕ => (3 : ℝ) * spEps n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (3 : ℝ))).mul spEps_tendsto_zero
    simpa using h
  have hcont : ContinuousAt (fun x : ℝ => x ^ p) 0 :=
    (Real.continuous_rpow_const hp.le).continuousAt
  have h : Tendsto (fun n : ℕ => (fun x : ℝ => x ^ p) (3 * spEps n)) atTop (𝓝 ((0 : ℝ) ^ p)) :=
    hcont.tendsto.comp h3
  simpa [Real.zero_rpow hp.ne'] using h

/-- Translation-invariant radial integral over `ball x r` of `|x - w|^{-s}`. -/
lemma sp_ball_integral_rpow {s r : ℝ} (hs : s < 3) (hr : 0 < r) (x : Pos) :
    (∫ y : Pos, (Metric.ball x r).indicator (fun w : Pos => ‖x - w‖ ^ (-s)) y) =
      4 * Real.pi * r ^ (3 - s) / (3 - s) := by
  have hshift : (∫ y : Pos, (Metric.ball x r).indicator
        (fun w : Pos => ‖x - w‖ ^ (-s)) y) =
      ∫ z : Pos, (Metric.ball (0 : Pos) r).indicator
        (fun w : Pos => ‖w‖ ^ (-s)) z := by
    rw [← integral_sub_left_eq_self (fun z : Pos =>
      (Metric.ball (0 : Pos) r).indicator (fun w : Pos => ‖w‖ ^ (-s)) z) volume x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hmem : y ∈ Metric.ball x r ↔ x - y ∈ Metric.ball (0 : Pos) r := by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
      rw [show y - x = -(x - y) by abel, norm_neg]
    dsimp only
    by_cases hy : y ∈ Metric.ball x r
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mp hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mpr hy)]
  rw [hshift, integral_indicator measurableSet_ball]
  exact CoulombCutoff.integral_rpow_norm_ball hs hr

/-- Uniform bound for the error of the regularised field values. -/
lemma spConv_sub_reg_bound {α R C c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) (x : Pos) :
    ‖spConv α ρ x - spRegConv α R ρ x‖ ≤
      C * 2 * (4 * Real.pi * (3 * R) ^ (3 - α) / (3 - α)) := by
  obtain ⟨Ck, hCk0, hKint, hKbd⟩ :=
    spKernelIntegralBound (α := α) (c := c) hα hα2 hc
  have hR3 : 0 < 3 * R := by positivity
  have hα3 : α < 3 := by linarith
  let K : Pos → Pos → Pos := fun x y => ρ y • rieszKernel α (x - y)
  let Kr : Pos → Pos → Pos := fun x y => ρ y • spRegKernel α R (x - y)
  have hmajor : Integrable (fun y : Pos =>
      C * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2))) volume :=
    (hKint x).const_mul C
  have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
    (RieszChaos.ProofsB.measurable_rieszKernel α).comp
      (measurable_const.sub measurable_id)
  have hKrmeas : Measurable (fun y : Pos => spRegKernel α R (x - y)) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous.measurable.comp
      (measurable_const.sub measurable_id)
  have hKint' : Integrable (K x) (volume : Measure Pos) := by
    refine hmajor.mono' (hρc.measurable.smul hKmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖ρ y • rieszKernel α (x - y)‖ ≤ _
    rw [norm_smul]
    calc ‖ρ y‖ * ‖rieszKernel α (x - y)‖
        ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
      _ = C * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
  have hKrint' : Integrable (Kr x) (volume : Measure Pos) := by
    refine hmajor.mono' (hρc.measurable.smul hKrmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖ρ y • spRegKernel α R (x - y)‖ ≤ _
    rw [norm_smul]
    have h1 : ‖ρ y‖ * ‖spRegKernel α R (x - y)‖ ≤
        (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
      mul_le_mul (hρ y) (spRegKernel_norm_le hR (x - y)) (norm_nonneg _)
        (mul_nonneg hC0 (Real.exp_pos _).le)
    calc ‖ρ y‖ * ‖spRegKernel α R (x - y)‖
        ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ := h1
      _ = C * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
  have hdiff_eq : spConv α ρ x - spRegConv α R ρ x =
      ∫ y : Pos, (K x y - Kr x y) := by
    rw [show spConv α ρ x = ∫ y, K x y from rfl,
      show spRegConv α R ρ x = ∫ y, Kr x y from rfl]
    exact (integral_sub hKint' hKrint').symm
  let base : Pos → ℝ := (Metric.ball (0 : Pos) (3 * R)).indicator
    (fun z : Pos => ‖z‖ ^ (-α))
  let Ind : Pos → ℝ := fun y => base (x - y)
  have hbase_int : Integrable base (volume : Measure Pos) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (CoulombCutoff.integrableOn_rpow_norm_ball (s := α) hα3 hR3)
  have hInd_int : Integrable Ind (volume : Measure Pos) :=
    hbase_int.comp_sub_left x
  have hInd_val : ∀ y : Pos, Ind y =
      (Metric.ball x (3 * R)).indicator (fun w : Pos => ‖x - w‖ ^ (-α)) y := by
    intro y
    have hmem : y ∈ Metric.ball x (3 * R) ↔ x - y ∈ Metric.ball (0 : Pos) (3 * R) := by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
      rw [show y - x = -(x - y) by abel, norm_neg]
    simp only [Ind, base]
    by_cases hy : y ∈ Metric.ball x (3 * R)
    · rw [Set.indicator_of_mem (hmem.mp hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hmem.mpr hy), Set.indicator_of_notMem hy]
  have hpoint : ∀ y : Pos, ‖K x y - Kr x y‖ ≤ C * 2 * Ind y := by
    intro y
    by_cases hyx : y = x
    · subst y
      have hK0 : K x x = 0 := by simp [K, rieszKernel_zero]
      have hzero : RieszChaos.ProofsB.rkFar α (R⁻¹ • (0 : Pos)) = 0 := by
        simp [RieszChaos.ProofsB.rkFar, RieszChaos.ProofsB.rkcut, rieszKernel_zero]
      have hS0 : spRegKernel α R (x - x) = 0 := by
        rw [show x - x = (0 : Pos) by abel, spRegKernel, hzero, smul_zero]
      have hKr0 : Kr x x = 0 := by
        change ρ x • spRegKernel α R (x - x) = 0
        rw [hS0, smul_zero]
      have hInd0 : Ind x = 0 := by
        rw [hInd_val x, Set.indicator_of_mem (Metric.mem_ball_self hR3)]
        simp [Real.zero_rpow (show -α ≠ 0 by linarith)]
      rw [hK0, hKr0, sub_self, norm_zero, hInd0, mul_zero]
    · have hz : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      have hzN : ‖rieszKernel α (x - y)‖ = ‖x - y‖ ^ (-α) :=
        norm_rieszKernel α hz
      have hKdiff : ‖rieszKernel α (x - y) - spRegKernel α R (x - y)‖ ≤
          2 * ‖rieszKernel α (x - y)‖ := by
        rw [norm_sub_rev]
        exact spRegKernel_sub_le_two hR (x - y)
      have h1 : ‖K x y - Kr x y‖ = ‖ρ y‖ *
          ‖rieszKernel α (x - y) - spRegKernel α R (x - y)‖ := by
        change ‖ρ y • rieszKernel α (x - y) - ρ y • spRegKernel α R (x - y)‖ = _
        rw [← smul_sub, norm_smul]
      have h2 : ‖K x y - Kr x y‖ ≤ C * (2 * ‖x - y‖ ^ (-α)) := by
        rw [h1, ← hzN]
        calc ‖ρ y‖ * ‖rieszKernel α (x - y) - spRegKernel α R (x - y)‖
            ≤ ‖ρ y‖ * (2 * ‖rieszKernel α (x - y)‖) :=
              mul_le_mul_of_nonneg_left hKdiff (norm_nonneg _)
          _ ≤ C * (2 * ‖rieszKernel α (x - y)‖) := by
              exact mul_le_mul_of_nonneg_right (sp_rho_le_const hC0 hc hρ y)
                (by positivity)
      by_cases hyball : y ∈ Metric.ball x (3 * R)
      · have hInd : Ind y = ‖x - y‖ ^ (-α) := by
          rw [hInd_val y, Set.indicator_of_mem hyball]
        rw [hInd]
        calc ‖K x y - Kr x y‖ ≤ C * (2 * ‖x - y‖ ^ (-α)) := h2
          _ = C * 2 * ‖x - y‖ ^ (-α) := by ring
      · have hfar : 3 * R ≤ ‖x - y‖ := by
          have hnot : ¬ dist y x < 3 * R := by simpa [Metric.mem_ball] using hyball
          rw [dist_eq_norm, norm_sub_rev] at hnot
          exact le_of_not_gt hnot
        have hbig : 2 * R < ‖x - y‖ := by linarith
        have heq : spRegKernel α R (x - y) = rieszKernel α (x - y) :=
          spRegKernel_eq_rieszKernel_of_two_mul_le hα hR (by linarith)
        have hInd : Ind y = 0 := by
          rw [hInd_val y, Set.indicator_of_notMem hyball]
        rw [hInd, mul_zero]
        have hzero : K x y - Kr x y = 0 := by
          change ρ y • rieszKernel α (x - y) - ρ y • spRegKernel α R (x - y) = 0
          rw [← smul_sub, heq, sub_self, smul_zero]
        rw [hzero, norm_zero]
  rw [hdiff_eq]
  have hmono : (∫ y : Pos, ‖K x y - Kr x y‖) ≤ ∫ y : Pos, C * 2 * Ind y := by
    exact integral_mono (hKint'.sub hKrint').norm (hInd_int.const_mul (C * 2)) hpoint
  have hint_eq : (∫ y : Pos, C * 2 * Ind y) =
      C * 2 * (4 * Real.pi * (3 * R) ^ (3 - α) / (3 - α)) := by
    rw [integral_const_mul]
    congr 1
    have hIntEq : (∫ y : Pos, Ind y) =
        ∫ y : Pos, (Metric.ball x (3 * R)).indicator
          (fun w : Pos => ‖x - w‖ ^ (-α)) y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => hInd_val y)
    rw [hIntEq, sp_ball_integral_rpow hα3 hR3 x]
  calc ‖∫ y : Pos, (K x y - Kr x y)‖
      ≤ ∫ y : Pos, ‖K x y - Kr x y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, C * 2 * Ind y := hmono
    _ = C * 2 * (4 * Real.pi * (3 * R) ^ (3 - α) / (3 - α)) := hint_eq


/-- Uniform bound for the error of the regularised field derivatives. -/
lemma spConvDeriv_sub_reg_bound {α R C c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) (x : Pos) :
    ‖spConvDeriv α ρ x - spRegConvDeriv α R ρ x‖ ≤
      C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi * (3 * R) ^ (2 - α) / (2 - α)) := by
  obtain ⟨hCder0, hKderInt, hKderBd⟩ :=
    spConvDerivC_spec α c hα hα2 hc
  have hρint : Integrable ρ (volume : Measure Pos) :=
    sp_rho_integrable hC0 hc hρc hρ
  have hR3 : 0 < 3 * R := by positivity
  have hα3 : 1 + α < 3 := by linarith
  have hαpos : 0 < α := by linarith
  let C0 : ℝ := spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)
  have hC00 : 0 ≤ C0 := by
    have h1 := (spRkFarDerivC_spec α hα).1
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
    simp only [C0]; nlinarith [hα]
  let Kd : Pos → Pos → (Pos →L[ℝ] Pos) :=
    fun x y => ρ y • fderiv ℝ (rieszKernel α) (x - y)
  let Krd : Pos → Pos → (Pos →L[ℝ] Pos) :=
    fun x y => ρ y • fderiv ℝ (spRegKernel α R) (x - y)
  have hKdmeas : Measurable (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) :=
    (measurable_fderiv ℝ (rieszKernel α)).comp
      (measurable_const.sub measurable_id)
  have hKrdmeas : Measurable (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
    ((spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv one_ne_zero).measurable.comp
      (measurable_const.sub measurable_id)
  have hmajor : Integrable (fun y : Pos =>
      C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2))) volume :=
    (hKderInt x).const_mul C
  have hKdint : Integrable (Kd x) (volume : Measure Pos) := by
    refine hmajor.mono' (hρc.measurable.smul hKdmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y)‖ ≤ _
    rw [norm_smul]
    calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖
        ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
      _ = C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hKrBound : ∀ y : Pos, ‖Krd x y‖ ≤ ‖ρ y‖ * B := by
    intro y
    change ‖ρ y • fderiv ℝ (spRegKernel α R) (x - y)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (spRegKernel_fderiv_bound hα hR (x - y)) (norm_nonneg _)
  have hKrdint : Integrable (Krd x) (volume : Measure Pos) :=
    (hρint.norm.mul_const B).mono' (hρc.measurable.smul hKrdmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall hKrBound)
  have hdiff_eq : spConvDeriv α ρ x - spRegConvDeriv α R ρ x =
      ∫ y : Pos, (Kd x y - Krd x y) := by
    rw [show spConvDeriv α ρ x = ∫ y, Kd x y from rfl,
      show spRegConvDeriv α R ρ x = ∫ y, Krd x y from rfl]
    exact (integral_sub hKdint hKrdint).symm
  let base : Pos → ℝ := (Metric.ball (0 : Pos) (3 * R)).indicator
    (fun z : Pos => ‖z‖ ^ (-(1 + α)))
  let Ind : Pos → ℝ := fun y => base (x - y)
  have hbase_int : Integrable base (volume : Measure Pos) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (CoulombCutoff.integrableOn_rpow_norm_ball (s := 1 + α) hα3 hR3)
  have hInd_int : Integrable Ind (volume : Measure Pos) :=
    hbase_int.comp_sub_left x
  have hInd_val : ∀ y : Pos, Ind y =
      (Metric.ball x (3 * R)).indicator (fun w : Pos => ‖x - w‖ ^ (-(1 + α))) y := by
    intro y
    have hmem : y ∈ Metric.ball x (3 * R) ↔ x - y ∈ Metric.ball (0 : Pos) (3 * R) := by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
      rw [show y - x = -(x - y) by abel, norm_neg]
    change (Metric.ball (0 : Pos) (3 * R)).indicator
        (fun w : Pos => ‖w‖ ^ (-(1 + α))) (x - y) =
      (Metric.ball x (3 * R)).indicator (fun w : Pos => ‖x - w‖ ^ (-(1 + α))) y
    by_cases hy : y ∈ Metric.ball x (3 * R)
    · rw [Set.indicator_of_mem (hmem.mp hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hmem.mpr hy), Set.indicator_of_notMem hy]
  have hpoint : ∀ᵐ y : Pos ∂(volume : Measure Pos),
      ‖Kd x y - Krd x y‖ ≤ C * C0 * Ind y := by
    have hne : ∀ᵐ y : Pos ∂(volume : Measure Pos), y ≠ x := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with y hyx
    have hz : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
    have hsub : ρ y • fderiv ℝ (rieszKernel α) (x - y) -
        ρ y • fderiv ℝ (spRegKernel α R) (x - y) =
        ρ y • (fderiv ℝ (rieszKernel α) (x - y) -
          fderiv ℝ (spRegKernel α R) (x - y)) :=
      (smul_sub (ρ y) _ _).symm
    have h1 : ‖Kd x y - Krd x y‖ = ‖ρ y‖ *
        ‖fderiv ℝ (rieszKernel α) (x - y) -
          fderiv ℝ (spRegKernel α R) (x - y)‖ := by
      change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y) -
        ρ y • fderiv ℝ (spRegKernel α R) (x - y)‖ = _
      rw [hsub, norm_smul]
    have h2 : ‖Kd x y - Krd x y‖ ≤ C * (C0 * ‖x - y‖ ^ (-(1 + α))) := by
      rw [h1]
      have hdiff := spRegKernel_fderiv_diff_le hα hα2 hR hz
      have hdiff' : ‖fderiv ℝ (rieszKernel α) (x - y) -
          fderiv ℝ (spRegKernel α R) (x - y)‖ ≤ C0 * ‖x - y‖ ^ (-(1 + α)) := by
        rw [norm_sub_rev]
        exact hdiff
      calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y) -
            fderiv ℝ (spRegKernel α R) (x - y)‖
          ≤ ‖ρ y‖ * (C0 * ‖x - y‖ ^ (-(1 + α))) :=
            mul_le_mul_of_nonneg_left hdiff' (norm_nonneg _)
        _ ≤ C * (C0 * ‖x - y‖ ^ (-(1 + α))) :=
            mul_le_mul_of_nonneg_right (sp_rho_le_const hC0 hc hρ y)
              (mul_nonneg hC00 (Real.rpow_nonneg (norm_nonneg _) _))
    by_cases hyball : y ∈ Metric.ball x (3 * R)
    · have hInd : Ind y = ‖x - y‖ ^ (-(1 + α)) := by
        rw [hInd_val y, Set.indicator_of_mem hyball]
      rw [hInd]
      calc ‖Kd x y - Krd x y‖ ≤ C * (C0 * ‖x - y‖ ^ (-(1 + α))) := h2
        _ = C * C0 * ‖x - y‖ ^ (-(1 + α)) := by ring
    · have hfar : 3 * R ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < 3 * R := by simpa [Metric.mem_ball] using hyball
        rw [dist_eq_norm, norm_sub_rev] at hnot
        exact le_of_not_gt hnot
      have hbig : 2 * R < ‖x - y‖ := by linarith
      have heq : spRegKernel α R =ᶠ[𝓝 (x - y)] rieszKernel α :=
        spRegKernel_eventuallyEq_rieszKernel hα hR hbig
      have hfd : fderiv ℝ (spRegKernel α R) (x - y) =
          fderiv ℝ (rieszKernel α) (x - y) := heq.fderiv_eq
      have hInd : Ind y = 0 := by
        rw [hInd_val y, Set.indicator_of_notMem hyball]
      rw [hInd, mul_zero]
      have hsub : ρ y • fderiv ℝ (rieszKernel α) (x - y) -
          ρ y • fderiv ℝ (spRegKernel α R) (x - y) =
          ρ y • (fderiv ℝ (rieszKernel α) (x - y) -
            fderiv ℝ (spRegKernel α R) (x - y)) :=
        (smul_sub (ρ y) _ _).symm
      change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y) -
        ρ y • fderiv ℝ (spRegKernel α R) (x - y)‖ ≤ 0
      rw [hsub, hfd, sub_self, smul_zero, norm_zero]
  rw [hdiff_eq]
  have hmono : (∫ y : Pos, ‖Kd x y - Krd x y‖) ≤ ∫ y : Pos, C * C0 * Ind y :=
    integral_mono_ae (hKdint.sub hKrdint).norm (hInd_int.const_mul (C * C0)) hpoint
  have hint_eq : (∫ y : Pos, C * C0 * Ind y) =
      C * C0 * (4 * Real.pi * (3 * R) ^ (2 - α) / (2 - α)) := by
    rw [integral_const_mul]
    congr 1
    have hIntEq : (∫ y : Pos, Ind y) =
        ∫ y : Pos, (Metric.ball x (3 * R)).indicator
          (fun w : Pos => ‖x - w‖ ^ (-(1 + α))) y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => hInd_val y)
    rw [hIntEq]
    have hrad := sp_ball_integral_rpow (s := 1 + α) hα3 hR3 x
    simpa [show 3 - (1 + α) = 2 - α by ring] using hrad
  calc ‖∫ y : Pos, (Kd x y - Krd x y)‖
      ≤ ∫ y : Pos, ‖Kd x y - Krd x y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, C * C0 * Ind y := hmono
    _ = C * C0 * (4 * Real.pi * (3 * R) ^ (2 - α) / (2 - α)) := hint_eq

lemma spRegConv_continuous {α R C c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    Continuous (spRegConv α R ρ) := by
  have hdiff : Differentiable ℝ (spRegConv α R ρ) :=
    fun x => (spRegConv_hasFDerivAt hα hα2 hR hC0 hc hρc hρ x).differentiableAt
  exact hdiff.continuous

lemma continuous_of_continuousOn_joint {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    {t : ℝ} (ht : t ∈ S) : Continuous (fun y : Pos => ρ t y) := by
  have hcomp : Continuous (fun y : Pos => ((t, y) : ℝ × Pos)) :=
    continuous_const.prodMk continuous_id
  have h : ContinuousOn (fun y : Pos => ρ t y) (univ : Set Pos) :=
    hρj.comp (f := fun y : Pos => ((t, y) : ℝ × Pos))
      (s := (univ : Set Pos)) (t := (S ×ˢ (univ : Set Pos)))
      hcomp.continuousOn (fun y _ => ⟨ht, mem_univ y⟩)
  exact continuousOn_univ.mp h

lemma spConv_error_tendsto {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c) :
    Tendsto (fun n : ℕ => C * 2 *
      (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α))) atTop (𝓝 0) := by
  have hpow := spEps_rpow_tendsto_zero (p := 3 - α) (by linarith)
  have hconst : Tendsto (fun n : ℕ =>
      (C * 2 * (4 * Real.pi / (3 - α))) * (3 * spEps n) ^ (3 - α))
      atTop (𝓝 ((C * 2 * (4 * Real.pi / (3 - α))) * 0)) := hpow.const_mul _
  have h0 : (C * 2 * (4 * Real.pi / (3 - α))) * 0 = 0 := mul_zero _
  rw [h0] at hconst
  exact hconst.congr fun n => by ring

lemma spConv_error_nonneg {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (n : ℕ) :
    0 ≤ C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α)) := by
  have hbase : 0 ≤ 3 * spEps n := mul_nonneg (by norm_num) (spEps_pos n).le
  have hr : 0 ≤ (3 * spEps n) ^ (3 - α) := Real.rpow_nonneg hbase _
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hden : 0 < 3 - α := by linarith
  positivity

lemma spConvDeriv_error_tendsto {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c) :
    Tendsto (fun n : ℕ => C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
      (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α))) atTop (𝓝 0) := by
  let C0 : ℝ := spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)
  have hpow := spEps_rpow_tendsto_zero (p := 2 - α) (by linarith)
  have hconst : Tendsto (fun n : ℕ =>
      (C * C0 * (4 * Real.pi / (2 - α))) * (3 * spEps n) ^ (2 - α))
      atTop (𝓝 ((C * C0 * (4 * Real.pi / (2 - α))) * 0)) := hpow.const_mul _
  have h0 : (C * C0 * (4 * Real.pi / (2 - α))) * 0 = 0 := mul_zero _
  rw [h0] at hconst
  exact hconst.congr fun n => by simp only [C0]; ring

lemma spConvDeriv_error_nonneg {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (n : ℕ) :
    0 ≤ C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
      (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)) := by
  have h1 := (spRkFarDerivC_spec α hα).1
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
  have hbase : 0 ≤ 3 * spEps n := mul_nonneg (by norm_num) (spEps_pos n).le
  have hr : 0 ≤ (3 * spEps n) ^ (2 - α) := Real.rpow_nonneg hbase _
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hC00 : 0 ≤ spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α) := by nlinarith [hα]
  have hden : 0 < 2 - α := by linarith
  positivity


end RieszChaos.I1
