module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernelGain
public import RieszChaos.ProofsB.StrongProfile.SFConvKernel

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvGainCore

/-!
# `C¹` regularity of the Riesz convolution for exponentially decaying densities

Exponential-weight counterpart of `SFConvKernel`/`SFConvLimit`/`SFConvMain`:
for `1 < α < 2` and a continuous density `ρ` with `‖ρ y‖ ≤ C exp (-a ‖y‖)`,
the Riesz convolution `spConv α ρ` is `C¹` with `fderiv = spConvDeriv α ρ`
and with a uniform derivative bound; jointly continuous in a time parameter
when `(t, y) ↦ ρ t y` is jointly continuous with uniform exponential bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- Exponential-weight version of `spConvDeriv_sub_reg_bound`. -/
lemma spExpConvDerivSubRegBound {α R C a : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) (x : Pos) :
    ‖spConvDeriv α ρ x - spRegConvDeriv α R ρ x‖ ≤
      C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi * (3 * R) ^ (2 - α) / (2 - α)) := by
  obtain ⟨hCder0, hKderInt, hKderBd⟩ := spExpKernelDerivC_spec α a hα hα2 ha
  have hρint : Integrable ρ (volume : Measure Pos) :=
    spExp_rho_integrable hC0 ha hρc hρ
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
    (measurable_fderiv ℝ (rieszKernel α)).comp (measurable_const.sub measurable_id)
  have hKrdmeas : Measurable (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
    ((spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv one_ne_zero).measurable.comp
      (measurable_const.sub measurable_id)
  have hmajor : Integrable (fun y : Pos =>
      C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖)))) volume :=
    (hKderInt x).const_mul C
  have hKdint : Integrable (Kd x) (volume : Measure Pos) := by
    refine hmajor.mono' (hρc.measurable.smul hKdmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y)‖ ≤ _
    rw [norm_smul]
    calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖
        ≤ (C * Real.exp (-(a * ‖y‖))) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
      _ = C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) := by ring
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
            mul_le_mul_of_nonneg_right (spExp_rho_le_const hC0 ha hρ y)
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

end RieszChaos.I1
