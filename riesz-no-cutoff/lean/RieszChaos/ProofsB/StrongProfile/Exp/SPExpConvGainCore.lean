module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernelGain
public import RieszChaos.ProofsB.StrongProfile.SFConvKernel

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

/-! ## Elementary bounds for exponential densities -/

lemma spExp_rho_le_const {C a : ℝ} (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) (y : Pos) :
    ‖ρ y‖ ≤ C := by
  have hexp : Real.exp (-(a * ‖y‖)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ a * ‖y‖ := mul_nonneg ha.le (norm_nonneg y)
    linarith
  calc ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖)) := hρ y
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC0
    _ = C := mul_one C

lemma spExp_rho_integrable {C a : ℝ} (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    Integrable ρ (volume : Measure Pos) := by
  have hmajor : Integrable (fun y : Pos => C * Real.exp (-(a * ‖y‖))) volume :=
    (spExp_integrable_exp_neg_norm ha).const_mul C
  refine hmajor.mono' hρc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  exact hρ y

/-- Constant for the exponential-weight derivative kernel bound. -/
noncomputable def spExpKernelDerivC (α a : ℝ) (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) : ℝ :=
  Classical.choose (spExpKernelDerivExpBound (α := α) (a := a) hα hα2 ha)

lemma spExpKernelDerivC_spec (α a : ℝ) (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    0 ≤ spExpKernelDerivC α a hα hα2 ha ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) ≤
          spExpKernelDerivC α a hα hα2 ha) :=
  Classical.choose_spec (spExpKernelDerivExpBound (α := α) (a := a) hα hα2 ha)

/-- Constant for the exponential-weight kernel bound. -/
noncomputable def spExpKernelValC (α a : ℝ) (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) : ℝ :=
  Classical.choose (spExp_kernel_exp_bound (α := α) (a := a) hα hα2 ha)

lemma spExpKernelValC_spec (α a : ℝ) (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    0 ≤ spExpKernelValC α a hα hα2 ha ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y)‖ * Real.exp (-a * ‖y‖)) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-a * ‖y‖)) ≤
          spExpKernelValC α a hα hα2 ha) :=
  Classical.choose_spec (spExp_kernel_exp_bound (α := α) (a := a) hα hα2 ha)

/-! ## The regularised convolution: derivative and continuity -/

lemma spExpRegConv_hasFDerivAt {α R C a : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) (x : Pos) :
    HasFDerivAt (spRegConv α R ρ) (spRegConvDeriv α R ρ x) x := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spExpKernelValC_spec α a hα hα2 ha
  have hKint' : ∀ x : Pos, Integrable (fun y : Pos =>
      ‖rieszKernel α (x - y)‖ * Real.exp (-(a * ‖y‖))) volume := by
    intro x
    simpa only [← neg_mul] using hKint x
  have hρint : Integrable ρ (volume : Measure Pos) :=
    spExp_rho_integrable hC0 ha hρc hρ
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  let F : Pos → Pos → Pos := fun x y => ρ y • spRegKernel α R (x - y)
  let F' : Pos → Pos → (Pos →L[ℝ] Pos) :=
    fun x y => ρ y • fderiv ℝ (spRegKernel α R) (x - y)
  have hKc : Continuous (fun z : Pos => spRegKernel α R z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous
  have hKdc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv (by simp)
  have hmeasF : ∀ x : Pos, AEStronglyMeasurable (F x) (volume : Measure Pos) := by
    intro x
    have hc' : Continuous (fun y : Pos => spRegKernel α R (x - y)) :=
      hKc.comp (continuous_const.sub continuous_id)
    exact hρc.aestronglyMeasurable.smul hc'.aestronglyMeasurable
  have hmeasF' : ∀ x : Pos, AEStronglyMeasurable (F' x) (volume : Measure Pos) := by
    intro x
    have hc' : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
      hKdc.comp (continuous_const.sub continuous_id)
    exact hρc.aestronglyMeasurable.smul hc'.aestronglyMeasurable
  have hFint : ∀ x : Pos, Integrable (F x) (volume : Measure Pos) := by
    intro x
    have hbound : ∀ y : Pos, ‖F x y‖ ≤
        C * (‖rieszKernel α (x - y)‖ * Real.exp (-(a * ‖y‖))) := by
      intro y
      change ‖ρ y • spRegKernel α R (x - y)‖ ≤ _
      rw [norm_smul]
      have h1 : ‖ρ y‖ * ‖spRegKernel α R (x - y)‖ ≤
          (C * Real.exp (-(a * ‖y‖))) * ‖rieszKernel α (x - y)‖ :=
        mul_le_mul (hρ y) (spRegKernel_norm_le hR (x - y)) (norm_nonneg _)
          (mul_nonneg hC0 (Real.exp_pos _).le)
      calc ‖ρ y‖ * ‖spRegKernel α R (x - y)‖
          ≤ (C * Real.exp (-(a * ‖y‖))) * ‖rieszKernel α (x - y)‖ := h1
        _ = C * (‖rieszKernel α (x - y)‖ * Real.exp (-(a * ‖y‖))) := by ring
    exact ((hKint' x).const_mul C).mono' (hmeasF x) (Filter.Eventually.of_forall hbound)
  have hF'bound : ∀ x' y : Pos, ‖F' x' y‖ ≤ ‖ρ y‖ * B := by
    intro x' y
    change ‖ρ y • fderiv ℝ (spRegKernel α R) (x' - y)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (spRegKernel_fderiv_bound hα hR (x' - y)) (norm_nonneg _)
  have hFdiff : ∀ y x' : Pos, HasFDerivAt (fun x : Pos => F x y) (F' x' y) x' := by
    intro y x'
    have hsub : HasFDerivAt (fun x : Pos => x - y) (ContinuousLinearMap.id ℝ Pos) x' :=
      (hasFDerivAt_id x').sub_const y
    have hKd : DifferentiableAt ℝ (spRegKernel α R) (x' - y) :=
      ((spRegKernel_contDiff (α := α) (R := R) hα).differentiable one_ne_zero) _
    have hcomp := (hKd.hasFDerivAt.comp x' hsub).const_smul (ρ y)
    have hcomp' : HasFDerivAt (fun x : Pos => ρ y • spRegKernel α R (x - y))
        (ρ y • fderiv ℝ (spRegKernel α R) (x' - y)) x' := by
      convert hcomp using 1
      · funext x
        rfl
      · simp [ContinuousLinearMap.comp_id]
    simpa [F, F'] using hcomp'
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
    (F := F) (F' := F') (bound := fun y : Pos => ‖ρ y‖ * B)
    (s := (Set.univ : Set Pos)) (x₀ := x) Filter.univ_mem
    (Filter.Eventually.of_forall hmeasF) (hFint x) (hmeasF' x)
    (Filter.Eventually.of_forall fun y x' _ => hF'bound x' y)
    (hρint.norm.mul_const B)
    (Filter.Eventually.of_forall fun y x' _ => hFdiff y x')

lemma spExpRegConvDeriv_continuous {α R C a : ℝ} (hα : 1 < α) (hR : 0 < R)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    Continuous (spRegConvDeriv α R ρ) := by
  have hρint : Integrable ρ (volume : Measure Pos) :=
    spExp_rho_integrable hC0 ha hρc hρ
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hKdc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv (by simp)
  have hmeas : ∀ x : Pos, AEStronglyMeasurable
      (fun y : Pos => ρ y • fderiv ℝ (spRegKernel α R) (x - y))
      (volume : Measure Pos) := by
    intro x
    have hc' : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
      hKdc.comp (continuous_const.sub continuous_id)
    exact hρc.aestronglyMeasurable.smul hc'.aestronglyMeasurable
  have hbound : ∀ x : Pos, ∀ᵐ y : Pos ∂(volume : Measure Pos),
      ‖ρ y • fderiv ℝ (spRegKernel α R) (x - y)‖ ≤ ‖ρ y‖ * B := by
    intro x
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (spRegKernel_fderiv_bound hα hR (x - y)) (norm_nonneg _)
  refine continuous_of_dominated (μ := (volume : Measure Pos))
    (bound := fun y : Pos => ‖ρ y‖ * B) hmeas hbound (hρint.norm.mul_const B) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  have hcont : Continuous (fun x : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
    hKdc.comp (continuous_id.sub continuous_const)
  have hcont' : Continuous (fun x : Pos => ρ y • fderiv ℝ (spRegKernel α R) (x - y)) :=
    hcont.const_smul (ρ y)
  simpa [spRegConvDeriv] using hcont'

/-! ## Uniform error bounds for the kernel regularisation -/

/-- Exponential-weight version of `spConv_sub_reg_bound`. -/
lemma spExpConvSubRegBound {α R C a : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) (x : Pos) :
    ‖spConv α ρ x - spRegConv α R ρ x‖ ≤
      C * 2 * (4 * Real.pi * (3 * R) ^ (3 - α) / (3 - α)) := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spExpKernelValC_spec α a hα hα2 ha
  have hKint' : ∀ x : Pos, Integrable (fun y : Pos =>
      ‖rieszKernel α (x - y)‖ * Real.exp (-(a * ‖y‖))) volume := by
    intro x
    simpa only [← neg_mul] using hKint x
  have hR3 : 0 < 3 * R := by positivity
  have hα3 : α < 3 := by linarith
  let K : Pos → Pos → Pos := fun x y => ρ y • rieszKernel α (x - y)
  let Kr : Pos → Pos → Pos := fun x y => ρ y • spRegKernel α R (x - y)
  have hmajor : Integrable (fun y : Pos =>
      C * (‖rieszKernel α (x - y)‖ * Real.exp (-(a * ‖y‖)))) volume :=
    (hKint' x).const_mul C
  have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
    (RieszChaos.ProofsB.measurable_rieszKernel α).comp (measurable_const.sub measurable_id)
  have hKrmeas : Measurable (fun y : Pos => spRegKernel α R (x - y)) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous.measurable.comp
      (measurable_const.sub measurable_id)
  have hKint' : Integrable (K x) (volume : Measure Pos) := by
    refine hmajor.mono' (hρc.measurable.smul hKmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖ρ y • rieszKernel α (x - y)‖ ≤ _
    rw [norm_smul]
    calc ‖ρ y‖ * ‖rieszKernel α (x - y)‖
        ≤ (C * Real.exp (-(a * ‖y‖))) * ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
      _ = C * (‖rieszKernel α (x - y)‖ * Real.exp (-(a * ‖y‖))) := by ring
  have hKrint' : Integrable (Kr x) (volume : Measure Pos) := by
    refine hmajor.mono' (hρc.measurable.smul hKrmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖ρ y • spRegKernel α R (x - y)‖ ≤ _
    rw [norm_smul]
    have h1 : ‖ρ y‖ * ‖spRegKernel α R (x - y)‖ ≤
        (C * Real.exp (-(a * ‖y‖))) * ‖rieszKernel α (x - y)‖ :=
      mul_le_mul (hρ y) (spRegKernel_norm_le hR (x - y)) (norm_nonneg _)
        (mul_nonneg hC0 (Real.exp_pos _).le)
    calc ‖ρ y‖ * ‖spRegKernel α R (x - y)‖
        ≤ (C * Real.exp (-(a * ‖y‖))) * ‖rieszKernel α (x - y)‖ := h1
      _ = C * (‖rieszKernel α (x - y)‖ * Real.exp (-(a * ‖y‖))) := by ring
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
              exact mul_le_mul_of_nonneg_right (spExp_rho_le_const hC0 ha hρ y)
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

end RieszChaos.I1
