module

public import VPFPChaos.Tracking.A4.GaussianKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A4 support: Gaussian mixtures, differentiation under the integral, radial gradient

For a finite mixing measure `μ` on `Pos = ℝ³`, the Gaussian-mixture density
`trkA4_gaussianMixture σ μ x = ∫ y, g_σ(x - y) dμ(y)` is differentiated under the
integral:
`HasFDerivAt (trkA4_gaussianMixture σ μ) (∫ y, D g_σ(x - y) dμ(y)) x`.
Writing the Fréchet derivative as a gradient gives the vector representation
`∇ρ(x) = ∫ y, ∇g_σ(x - y) dμ(y)` and, via the radial decomposition of the Gaussian
gradient kernel, the radial-density representation
`∇ρ(x) = ∫ y, (radial density at |x-y|) • (radial unit direction at x-y) dμ(y)`.
The mixture gradient also inherits the explicit `L¹` bound `‖∇ρ‖₁ ≤ (4/σ) μ(Pos)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Real Filter
open scoped RealInnerProductSpace NNReal ENNReal

/-- The Gaussian-mixture density with variance parameter `σ²` and finite mixing measure `μ`. -/
noncomputable def trkA4_gaussianMixture (σ : ℝ) (μ : Measure Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, trkA4_gaussDensity σ (x - y) ∂μ

/-- A global bound for the norm of the Gaussian derivative kernel. -/
lemma trkA4_gaussFDerivKernel_norm_le {σ : ℝ} (hσ : 0 < σ) (z : Pos) :
    ‖trkA4_gaussFDerivKernel σ z‖ ≤ trkA4_gaussNorm σ * (Real.sqrt 2 / σ) := by
  rw [trkA4_gaussFDerivKernel_norm_eq_gradVec hσ z]
  refine (trkA4_gaussGradVec_norm_le hσ z).trans ?_
  have hnn : 0 ≤ trkA4_gaussNorm σ * (Real.sqrt 2 / σ) := by
    have h := (trkA4_gaussNorm_pos hσ).le
    positivity
  have hexp_le : Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) ≤ 1 := by
    have hle : -(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2 ≤ 0 := by
      have h : 0 ≤ (1 / (4 * σ ^ 2)) * ‖z‖ ^ 2 := by positivity
      linarith
    simpa using Real.exp_le_exp.mpr hle
  calc trkA4_gaussNorm σ * (Real.sqrt 2 / σ) *
        Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)
      ≤ trkA4_gaussNorm σ * (Real.sqrt 2 / σ) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hnn
    _ = trkA4_gaussNorm σ * (Real.sqrt 2 / σ) := by ring


/-- Joint expression of the shifted Gaussian kernel derivative as `fderiv`. -/
lemma trkA4_gaussDensity_fderiv_prod_eq {σ : ℝ} (hσ : 0 < σ) (p : Pos × Pos) :
    fderiv ℝ (fun x : Pos => trkA4_gaussDensity σ (x - p.2)) p.1 =
      trkA4_gaussFDerivKernel σ (p.1 - p.2) :=
  (trkA4_gaussDensity_hasFDerivAt hσ p.2 p.1).fderiv

/-- Joint measurability of `(x,y) ↦ D_x g_σ(x - y)` expressed as `fderiv`. -/
lemma trkA4_gaussDensity_fderiv_measurable_prod {σ : ℝ} (hσ : 0 < σ) :
    Measurable (fun p : Pos × Pos =>
      fderiv ℝ (fun x : Pos => trkA4_gaussDensity σ (x - p.2)) p.1) := by
  have heq : (fun p : Pos × Pos =>
      fderiv ℝ (fun x : Pos => trkA4_gaussDensity σ (x - p.2)) p.1) =
      fun p : Pos × Pos => trkA4_gaussFDerivKernel σ (p.1 - p.2) := by
    funext p
    exact trkA4_gaussDensity_fderiv_prod_eq hσ p
  rw [heq]
  exact trkA4_gaussFDerivKernel_measurable_prod σ

/-- Joint `AEMeasurable` form of the kernel-derivative measurability theorem on a product. -/
lemma trkA4_gaussDensity_fderiv_aemeasurable_prod {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) :
    AEMeasurable (fun p : Pos × Pos =>
      fderiv ℝ (fun x : Pos => trkA4_gaussDensity σ (x - p.2)) p.1) (volume.prod μ) :=
  (trkA4_gaussDensity_fderiv_measurable_prod hσ).aemeasurable

/-- Integrability of a shifted Gaussian density against a finite measure. -/
lemma trkA4_integrable_gaussDensity_shift {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] (x : Pos) :
    Integrable (fun y : Pos => trkA4_gaussDensity σ (x - y)) μ := by
  have hcont : Continuous (fun y : Pos => trkA4_gaussDensity σ (x - y)) :=
    (trkA4_gaussDensity_continuous σ).comp (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable (trkA4_gaussNorm σ)
    (Filter.Eventually.of_forall fun y => ?_)
  have hd_nn : 0 ≤ trkA4_gaussDensity σ (x - y) := trkA4_gaussDensity_nonneg hσ _
  have hexp_le : trkA4_gaussExp σ (x - y) ≤ 1 := by
    unfold trkA4_gaussExp
    have hle : -(1 / (2 * σ ^ 2)) * ‖x - y‖ ^ 2 ≤ 0 := by
      have h : 0 ≤ (1 / (2 * σ ^ 2)) * ‖x - y‖ ^ 2 := by positivity
      linarith
    simpa using Real.exp_le_exp.mpr hle
  rw [Real.norm_of_nonneg hd_nn]
  unfold trkA4_gaussDensity
  calc trkA4_gaussNorm σ * trkA4_gaussExp σ (x - y)
      ≤ trkA4_gaussNorm σ * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (trkA4_gaussNorm_pos hσ).le
    _ = trkA4_gaussNorm σ := by ring

/-- Integrability of the shifted Gaussian gradient-kernel vector against a finite measure. -/
lemma trkA4_integrable_gaussGradVec_shift {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] (x : Pos) :
    Integrable (fun y : Pos => trkA4_gaussGradVec σ (x - y)) μ := by
  have hcont : Continuous (fun y : Pos => trkA4_gaussGradVec σ (x - y)) := by
    unfold trkA4_gaussGradVec
    have hsc : Continuous (fun y : Pos => -(σ ^ 2)⁻¹ * trkA4_gaussDensity σ (x - y)) :=
      continuous_const.mul ((trkA4_gaussDensity_continuous σ).comp
        (continuous_const.sub continuous_id))
    exact hsc.smul (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (trkA4_gaussNorm σ * (Real.sqrt 2 / σ)) (Filter.Eventually.of_forall fun y => ?_)
  have h := trkA4_gaussGradVec_norm_le hσ (x - y)
  have hnn : 0 ≤ trkA4_gaussNorm σ * (Real.sqrt 2 / σ) := by
    have := (trkA4_gaussNorm_pos hσ).le
    positivity
  have hexp_le : Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - y‖ ^ 2) ≤ 1 := by
    have hle : -(1 / (4 * σ ^ 2)) * ‖x - y‖ ^ 2 ≤ 0 := by
      have h' : 0 ≤ (1 / (4 * σ ^ 2)) * ‖x - y‖ ^ 2 := by positivity
      linarith
    simpa using Real.exp_le_exp.mpr hle
  calc ‖trkA4_gaussGradVec σ (x - y)‖
      ≤ trkA4_gaussNorm σ * (Real.sqrt 2 / σ) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - y‖ ^ 2) := h
    _ ≤ trkA4_gaussNorm σ * (Real.sqrt 2 / σ) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hnn
    _ = trkA4_gaussNorm σ * (Real.sqrt 2 / σ) := by ring

/-- Derivative-under-the-integral identity for a Gaussian-mixture density:
the Fréchet derivative is the integral of the Gaussian kernel derivative. -/
theorem trkA4_gaussianMixture_hasFDerivAt {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] (x : Pos) :
    HasFDerivAt (trkA4_gaussianMixture σ μ)
      (∫ y : Pos, trkA4_gaussFDerivKernel σ (x - y) ∂μ) x := by
  classical
  let F : Pos → Pos → ℝ := fun x y => trkA4_gaussDensity σ (x - y)
  let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x y => trkA4_gaussFDerivKernel σ (x - y)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (μ := μ) (x₀ := x) (s := Set.univ)
    (bound := fun _ : Pos => trkA4_gaussNorm σ * (Real.sqrt 2 / σ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x' : Pos => by
      have hcont : Continuous (fun y : Pos => trkA4_gaussDensity σ (x' - y)) :=
        (trkA4_gaussDensity_continuous σ).comp (continuous_const.sub continuous_id)
      simpa [F] using hcont.aestronglyMeasurable)
    (by simpa [F] using trkA4_integrable_gaussDensity_shift hσ μ x)
    (by
      have hcont : Continuous (fun y : Pos => trkA4_gaussFDerivKernel σ (x - y)) :=
        (trkA4_gaussFDerivKernel_continuous σ).comp (continuous_const.sub continuous_id)
      simpa [F'] using hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y x' _ => by
      simpa [F'] using trkA4_gaussFDerivKernel_norm_le hσ (x' - y))
    (integrable_const (trkA4_gaussNorm σ * (Real.sqrt 2 / σ)))
    (Filter.Eventually.of_forall fun y x' _ => by
      simpa [F, F'] using trkA4_gaussDensity_hasFDerivAt hσ y x')
  unfold trkA4_gaussianMixture
  simpa only [F, F'] using hmain

/-- The `fderiv` form of the derivative-under-the-integral identity. -/
lemma trkA4_gaussianMixture_fderiv {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] (x : Pos) :
    fderiv ℝ (trkA4_gaussianMixture σ μ) x =
      ∫ y : Pos, trkA4_gaussFDerivKernel σ (x - y) ∂μ :=
  (trkA4_gaussianMixture_hasFDerivAt hσ μ x).fderiv

/-- Riesz duality sends the Gaussian derivative CLM to the gradient vector. -/
lemma trkA4_toDual_symm_gaussFDerivKernel (σ : ℝ) (z : Pos) :
    (InnerProductSpace.toDual ℝ Pos).symm (trkA4_gaussFDerivKernel σ z) =
      trkA4_gaussGradVec σ z := by
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply, trkA4_gaussFDerivKernel_apply]

/-- Vector form of the derivative-under-the-integral identity:
`∇(g_σ * μ)(x) = ∫ ∇g_σ(x - y) dμ(y)`. -/
theorem trkA4_gaussianMixture_gradient_eq_integral {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] (x : Pos) :
    gradient (trkA4_gaussianMixture σ μ) x =
      ∫ y : Pos, trkA4_gaussGradVec σ (x - y) ∂μ := by
  unfold gradient
  rw [trkA4_gaussianMixture_fderiv hσ μ x]
  have hcomm := LinearIsometry.integral_comp_comm (μ := μ)
    ((InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry)
    (fun y : Pos => trkA4_gaussFDerivKernel σ (x - y))
  change (InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry
      (∫ y : Pos, trkA4_gaussFDerivKernel σ (x - y) ∂μ) =
    ∫ y : Pos, trkA4_gaussGradVec σ (x - y) ∂μ
  rw [← hcomm]
  apply integral_congr_ae
  filter_upwards with y
  exact trkA4_toDual_symm_gaussFDerivKernel σ (x - y)

/-- Radial-density representation of the Gaussian-mixture spatial gradient:
`∇ρ(x) = ∫ (radial density at |x-y|) • (radial direction of x-y) dμ(y)`. -/
theorem trkA4_gaussianMixture_gradient_radial {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] (x : Pos) :
    gradient (trkA4_gaussianMixture σ μ) x =
      ∫ y : Pos,
        trkA4_gaussRadialDensity σ (x - y) • trkA4_radialDirection (x - y) ∂μ := by
  rw [trkA4_gaussianMixture_gradient_eq_integral hσ μ x]
  apply integral_congr_ae
  filter_upwards with y
  exact trkA4_gaussGradVec_eq_radial σ (x - y)

/-- Pointwise norm bound for the Gaussian-mixture gradient. -/
lemma trkA4_norm_gaussianMixture_gradient_le {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] (x : Pos) :
    ‖gradient (trkA4_gaussianMixture σ μ) x‖ ≤
      ∫ y : Pos, ‖trkA4_gaussGradVec σ (x - y)‖ ∂μ := by
  rw [trkA4_gaussianMixture_gradient_eq_integral hσ μ x]
  exact norm_integral_le_integral_norm _

/-- `lintegral` form of the kernel gradient `L¹` bound. -/
lemma trkA4_lintegral_norm_gaussGradVec_le {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ z : Pos, ENNReal.ofReal ‖trkA4_gaussGradVec σ z‖ ∂volume ≤
      ENNReal.ofReal (4 / σ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (trkA4_integrable_norm_gaussGradVec hσ)
    (Filter.Eventually.of_forall fun z => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (trkA4_integral_norm_gaussGradVec_le hσ)

/-- Explicit `L¹` bound for the Gaussian-mixture gradient:
`∫ |∇(g_σ * μ)| ≤ (4/σ) μ(Pos)`. -/
theorem trkA4_lintegral_norm_gaussianMixture_gradient_le {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure Pos) [IsFiniteMeasure μ] :
    ∫⁻ x : Pos, ENNReal.ofReal ‖gradient (trkA4_gaussianMixture σ μ) x‖ ∂volume ≤
      ENNReal.ofReal (4 / σ) * μ Set.univ := by
  have hpoint : ∀ x : Pos,
      ENNReal.ofReal ‖gradient (trkA4_gaussianMixture σ μ) x‖ ≤
        ∫⁻ y : Pos, ENNReal.ofReal ‖trkA4_gaussGradVec σ (x - y)‖ ∂μ := by
    intro x
    have hreal := trkA4_norm_gaussianMixture_gradient_le hσ μ x
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    have hint : Integrable (fun y : Pos => ‖trkA4_gaussGradVec σ (x - y)‖) μ :=
      (trkA4_integrable_gaussGradVec_shift hσ μ x).norm
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => norm_nonneg _)
  have houter : ∫⁻ x : Pos, ENNReal.ofReal ‖gradient (trkA4_gaussianMixture σ μ) x‖ ∂volume
      ≤ ∫⁻ x : Pos, ∫⁻ y : Pos,
          ENNReal.ofReal ‖trkA4_gaussGradVec σ (x - y)‖ ∂μ ∂volume :=
    lintegral_mono hpoint
  have huncurry : AEMeasurable
      (Function.uncurry fun x y : Pos => ENNReal.ofReal ‖trkA4_gaussGradVec σ (x - y)‖)
      (volume.prod μ) := by
    have hcont : Continuous (fun p : Pos × Pos =>
        ENNReal.ofReal ‖trkA4_gaussGradVec σ (p.1 - p.2)‖) :=
      ENNReal.continuous_ofReal.comp
        (continuous_norm.comp (trkA4_gaussGradVec_continuous_prod σ))
    exact hcont.measurable.aemeasurable
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure Pos)) (ν := μ) huncurry
  have htrans : ∀ y : Pos,
      (∫⁻ x : Pos, ENNReal.ofReal ‖trkA4_gaussGradVec σ (x - y)‖ ∂volume) =
        ∫⁻ z : Pos, ENNReal.ofReal ‖trkA4_gaussGradVec σ z‖ ∂volume := by
    intro y
    exact lintegral_sub_right_eq_self
      (fun z : Pos => ENNReal.ofReal ‖trkA4_gaussGradVec σ z‖) y
  calc ∫⁻ x : Pos, ENNReal.ofReal ‖gradient (trkA4_gaussianMixture σ μ) x‖ ∂volume
      ≤ ∫⁻ x : Pos, ∫⁻ y : Pos,
          ENNReal.ofReal ‖trkA4_gaussGradVec σ (x - y)‖ ∂μ ∂volume := houter
    _ = ∫⁻ y : Pos, ∫⁻ x : Pos,
          ENNReal.ofReal ‖trkA4_gaussGradVec σ (x - y)‖ ∂volume ∂μ := hswap
    _ = ∫⁻ y : Pos,
          (∫⁻ z : Pos, ENNReal.ofReal ‖trkA4_gaussGradVec σ z‖ ∂volume) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards with y
        rw [htrans y]
    _ = (∫⁻ z : Pos, ENNReal.ofReal ‖trkA4_gaussGradVec σ z‖ ∂volume) * μ Set.univ := by
        rw [lintegral_const]
    _ ≤ ENNReal.ofReal (4 / σ) * μ Set.univ := by
        gcongr
        exact trkA4_lintegral_norm_gaussGradVec_le hσ

end VPFPChaos.Tracking.A4
