module
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetBounds01

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetBase

/-!
# Bounds and regularisation errors for convolution jets
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos
lemma dConvJetML_sub_regDConvJetML_bound {α R C c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} (hΦc : Continuous Φ)
    (hΦ : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    ‖dConvJetML α j Φ x - regDConvJetML α R j Φ x‖ ≤
      C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi * (3 * R) ^ (2 - α) / (2 - α)) := by
  have hR3 : 0 < 3 * R := by positivity
  have hα3 : 1 + α < 3 := by linarith
  have hαpos : 0 < α := by linarith
  let C0 : ℝ := spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)
  have hC00 : 0 ≤ C0 := by
    have h1 := (spRkFarDerivC_spec α hα).1
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
    simp only [C0]; nlinarith [hα]
  let K : Pos → Pos → (Pos [×(j + 1)]→L[ℝ] Pos) := fun x y =>
    kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y))
  let Kr : Pos → Pos → (Pos [×(j + 1)]→L[ℝ] Pos) := fun x y =>
    kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))
  have hKint' : Integrable (K x) (volume : Measure Pos) :=
    integrable_kernelJetDeriv_fderiv hα hα2 hC0 hc hΦc hΦ x
  have hKrint' : Integrable (Kr x) (volume : Measure Pos) :=
    integrable_kernelJetDeriv_reg hα hR hC0 hc hΦc hΦ x
  have hdiff_eq : dConvJetML α j Φ x - regDConvJetML α R j Φ x =
      ∫ y : Pos, (K x y - Kr x y) := by
    rw [show dConvJetML α j Φ x = ∫ y, K x y from rfl,
      show regDConvJetML α R j Φ x = ∫ y, Kr x y from rfl]
    exact (integral_sub hKint' hKrint').symm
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
    simp only [Ind, base]
    by_cases hy : y ∈ Metric.ball x (3 * R)
    · rw [Set.indicator_of_mem (hmem.mp hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hmem.mpr hy), Set.indicator_of_notMem hy]
  have hΦle : ∀ y : Pos, ‖Φ y‖ ≤ C := by
    intro y
    calc ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖)) := hΦ y
      _ ≤ C * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])
      _ = C := mul_one C
  have hne : ∀ᵐ y : Pos ∂(volume : Measure Pos), y ≠ x := by
    rw [MeasureTheory.ae_iff]
    simp
  have hpoint : ∀ᵐ y : Pos ∂(volume : Measure Pos), ‖K x y - Kr x y‖ ≤ C * C0 * Ind y := by
    filter_upwards [hne] with y hyx
    have hz : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
    have h1 : ‖K x y - Kr x y‖ ≤ ‖Φ y‖ *
        ‖fderiv ℝ (rieszKernel α) (x - y) - fderiv ℝ (spRegKernel α R) (x - y)‖ := by
      have h := norm_kernelJetDeriv_sub_le (L₁ := Φ y) (L₂ := Φ y)
        (A₁ := fderiv ℝ (rieszKernel α) (x - y))
        (A₂ := fderiv ℝ (spRegKernel α R) (x - y))
      simpa using h
    have hdiff := spRegKernel_fderiv_diff_le hα hα2 hR hz
    have hdiff' : ‖fderiv ℝ (rieszKernel α) (x - y) -
        fderiv ℝ (spRegKernel α R) (x - y)‖ ≤ C0 * ‖x - y‖ ^ (-(1 + α)) := by
      rw [norm_sub_rev]
      exact hdiff
    have h2 : ‖K x y - Kr x y‖ ≤ C * (C0 * ‖x - y‖ ^ (-(1 + α))) := by
      calc ‖K x y - Kr x y‖
          ≤ ‖Φ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y) -
              fderiv ℝ (spRegKernel α R) (x - y)‖ := h1
        _ ≤ ‖Φ y‖ * (C0 * ‖x - y‖ ^ (-(1 + α))) :=
            mul_le_mul_of_nonneg_left hdiff' (norm_nonneg _)
        _ ≤ C * (C0 * ‖x - y‖ ^ (-(1 + α))) :=
            mul_le_mul_of_nonneg_right (hΦle y)
              (mul_nonneg hC00 (Real.rpow_nonneg (norm_nonneg _) _))
    by_cases hyball : y ∈ Metric.ball x (3 * R)
    · have hInd : Ind y = ‖x - y‖ ^ (-(1 + α)) := by
        rw [hInd_val y, Set.indicator_of_mem hyball]
      rw [hInd]
      calc ‖K x y - Kr x y‖ ≤ C * (C0 * ‖x - y‖ ^ (-(1 + α))) := h2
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
      have hzero : K x y - Kr x y = 0 := by
        change kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y)) -
          kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y)) = 0
        rw [hfd, sub_self]
      rw [hzero, norm_zero]
  rw [hdiff_eq]
  have hmono : (∫ y : Pos, ‖K x y - Kr x y‖) ≤ ∫ y : Pos, C * C0 * Ind y :=
    integral_mono_ae (hKint'.sub hKrint').norm (hInd_int.const_mul (C * C0)) hpoint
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
  calc ‖∫ y : Pos, (K x y - Kr x y)‖
      ≤ ∫ y : Pos, ‖K x y - Kr x y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, C * C0 * Ind y := hmono
    _ = C * C0 * (4 * Real.pi * (3 * R) ^ (2 - α) / (2 - α)) := hint_eq
    _ = C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi * (3 * R) ^ (2 - α) / (2 - α)) := rfl


/-! ## Continuity of the derivative candidate -/

lemma continuous_regDConvJetML {α R C c : ℝ} (hα : 1 < α) (hR : 0 < R)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    Continuous (fun x : Pos => regDConvJetML α R j Φ x) := by
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hB0 : 0 ≤ B := mul_nonneg (spRkFarDerivC_spec α hα).1 (Real.rpow_nonneg hR.le _)
  let bound : Pos → ℝ := fun y => C * B * Real.exp (-(c * ‖y‖))
  have hb_int : Integrable bound volume :=
    (spExp_integrable_exp_neg_norm hc).const_mul (C * B)
  have hfKc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv (by simp)
  have hcont_on : ContinuousOn (fun x : Pos => ∫ y : Pos,
      kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y)))
      (Set.univ : Set Pos) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos)) (X := Pos)
      (G := Pos [×(j + 1)]→L[ℝ] Pos)
      (F := fun x y => kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y)))
      (bound := bound) (s := Set.univ) ?_ ?_ hb_int ?_
    · intro x _
      have hcont_y : Continuous (fun y : Pos =>
          kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))) := by
        have hfy : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
          hfKc.comp (continuous_const.sub continuous_id)
        have hcomp : Continuous ((fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
            kernelJetDeriv j p.1 p.2) ∘ (fun y : Pos =>
              (Φ y, fderiv ℝ (spRegKernel α R) (x - y)))) :=
          (continuous_kernelJetDeriv j).comp (hΦc.prodMk hfy)
        simpa [Function.comp_def] using hcomp
      exact aestronglyMeasurable_of_continuousOn_compl_null hcont_y.continuousOn
        MeasurableSet.univ (by simp)
    · intro x _
      filter_upwards with y
      calc ‖kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))‖
          ≤ ‖Φ y‖ * ‖fderiv ℝ (spRegKernel α R) (x - y)‖ := norm_kernelJetDeriv_le _ _
        _ ≤ ‖Φ y‖ * B :=
            mul_le_mul_of_nonneg_left (spRegKernel_fderiv_bound hα hR (x - y)) (norm_nonneg _)
        _ ≤ (C * Real.exp (-(c * ‖y‖))) * B :=
            mul_le_mul_of_nonneg_right (hΦd y) hB0
        _ = bound y := by simp only [bound]; ring
    · refine Filter.Eventually.of_forall fun y => ?_
      have hfx : Continuous (fun x : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
        hfKc.comp (continuous_id.sub continuous_const)
      have hcomp : Continuous ((fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
          kernelJetDeriv j p.1 p.2) ∘ (fun x : Pos =>
            (Φ y, fderiv ℝ (spRegKernel α R) (x - y)))) :=
        (continuous_kernelJetDeriv j).comp (continuous_const.prodMk hfx)
      have hc : Continuous (fun x : Pos =>
          kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))) := by
        simpa [Function.comp_def] using hcomp
      exact hc.continuousOn
  simpa [regDConvJetML] using hcont_on

lemma tendstoUniformly_regDConvJetML {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    TendstoUniformly (fun n : ℕ => regDConvJetML α (spEps n) j Φ) (dConvJetML α j Φ) atTop := by
  let C0 : ℝ := spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)
  have hC00 : 0 ≤ C0 := by
    have h1 := (spRkFarDerivC_spec α hα).1
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
    simp only [C0]; nlinarith [hα]
  have hden : 0 < 2 - α := by linarith
  have hpow := spEps_rpow_tendsto_zero (p := 2 - α) hden
  have hconst : Tendsto (fun n : ℕ =>
      (C * C0 * (4 * Real.pi / (2 - α))) * (3 * spEps n) ^ (2 - α))
      atTop (𝓝 ((C * C0 * (4 * Real.pi / (2 - α))) * 0)) :=
    hpow.const_mul _
  have htend : Tendsto (fun n : ℕ =>
      C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α))) atTop (𝓝 0) := by
    have h0 : (C * C0 * (4 * Real.pi / (2 - α))) * 0 = 0 := mul_zero _
    rw [h0] at hconst
    refine hconst.congr fun n => ?_
    ring
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp htend) ε hε
  filter_upwards [hev] with n hn
  intro x
  have hb0 : 0 ≤ C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)) := by
    have hbase : 0 ≤ 3 * spEps n :=
      mul_nonneg (by norm_num) (spEps_pos n).le
    have hr : 0 ≤ (3 * spEps n) ^ (2 - α) := Real.rpow_nonneg hbase _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
  rw [dist_eq_norm]
  calc ‖dConvJetML α j Φ x - regDConvJetML α (spEps n) j Φ x‖
      ≤ C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)) := by
        have h := dConvJetML_sub_regDConvJetML_bound (α := α) (R := spEps n)
          (C := C) (c := c) hα hα2 (spEps_pos n) hC0 hc hΦc hΦd x
        simpa [C0] using h
    _ < ε := hn

lemma continuous_dConvJetML {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    Continuous (fun x : Pos => dConvJetML α j Φ x) := by
  have hunif := tendstoUniformly_regDConvJetML (j := j) (Φ := Φ) hα hα2 hC0 hc hΦc hΦd
  have hreg : ∀ n : ℕ, Continuous (fun x : Pos => regDConvJetML α (spEps n) j Φ x) :=
    fun n => continuous_regDConvJetML hα (spEps_pos n) hC0 hc hΦc hΦd
  exact hunif.continuous (Filter.Eventually.of_forall hreg).frequently



end RieszChaos.I1
