module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A4 support: Gaussian kernel differentiation library

Standalone real-analysis layer for normalised Gaussian kernels on `Pos = ℝ³`:
`g_σ(z) = (2πσ²)^{-3/2} exp(-|z|²/(2σ²))`, its explicit Fréchet derivative
`D g_σ(z) = -(σ²)⁻¹ g_σ(z) • innerSL ℝ z` (and the corresponding gradient vector
`-(σ²)⁻¹ g_σ(z) • z`), the radial decomposition of the gradient kernel into a
scalar radial density times the radial unit direction, and the explicit `L¹`
gradient bound `∫ |∇g_σ| ≤ 4/σ`.  Joint continuity/measurability of
`(x,y) ↦ D g_σ(x-y)` on the product is included for Fubini-type uses.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Real Filter
open scoped RealInnerProductSpace NNReal ENNReal

/-- The unnormalised Gaussian exponential `exp(-|z|²/(2σ²))`. -/
noncomputable def trkA4_gaussExp (σ : ℝ) (z : Pos) : ℝ :=
  Real.exp (-(1 / (2 * σ ^ 2)) * ‖z‖ ^ 2)

/-- The normalisation constant `(2πσ²)^{-3/2}` of the Gaussian density in `ℝ³`. -/
noncomputable def trkA4_gaussNorm (σ : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(3 / 2 : ℝ))

/-- The normalised Gaussian density on `Pos` with variance parameter `σ²`. -/
noncomputable def trkA4_gaussDensity (σ : ℝ) (z : Pos) : ℝ :=
  trkA4_gaussNorm σ * trkA4_gaussExp σ z

/-- The Fréchet derivative `D_x g_σ(x-y)` as a continuous linear functional of `x`. -/
noncomputable def trkA4_gaussFDerivKernel (σ : ℝ) (z : Pos) : Pos →L[ℝ] ℝ :=
  (-(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z) • innerSL ℝ z

/-- The gradient vector `∇g_σ(z)` of the normalised Gaussian density. -/
noncomputable def trkA4_gaussGradVec (σ : ℝ) (z : Pos) : Pos :=
  (-(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z) • z

/-- The scalar radial profile `r ↦ -(r/σ²) g_σ(r)` of the Gaussian gradient. -/
noncomputable def trkA4_gaussRadialProfile (σ r : ℝ) : ℝ :=
  -(r / σ ^ 2) * trkA4_gaussNorm σ *
    Real.exp (-(1 / (2 * σ ^ 2)) * r ^ 2)

/-- The radial density of the Gaussian gradient kernel at `z` (depends on `‖z‖`). -/
noncomputable def trkA4_gaussRadialDensity (σ : ℝ) (z : Pos) : ℝ :=
  trkA4_gaussRadialProfile σ ‖z‖

/-- Radial unit direction `z/|z|`, set to `0` at the origin. -/
noncomputable def trkA4_radialDirection (z : Pos) : Pos :=
  if z = 0 then 0 else (‖z‖⁻¹) • z

/-- Nonnegativity of the normalisation constant for `σ > 0`. -/
lemma trkA4_gaussNorm_pos {σ : ℝ} (hσ : 0 < σ) : 0 < trkA4_gaussNorm σ := by
  unfold trkA4_gaussNorm
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of the Gaussian density. -/
lemma trkA4_gaussDensity_nonneg {σ : ℝ} (hσ : 0 < σ) (z : Pos) :
    0 ≤ trkA4_gaussDensity σ z := by
  unfold trkA4_gaussDensity trkA4_gaussExp
  exact mul_nonneg (trkA4_gaussNorm_pos hσ).le (Real.exp_pos _).le

/-- Continuity of the unnormalised Gaussian exponential. -/
lemma trkA4_gaussExp_continuous (σ : ℝ) : Continuous (trkA4_gaussExp σ) := by
  unfold trkA4_gaussExp
  fun_prop

/-- Continuity of the normalised Gaussian density. -/
lemma trkA4_gaussDensity_continuous (σ : ℝ) : Continuous (trkA4_gaussDensity σ) := by
  unfold trkA4_gaussDensity
  exact continuous_const.mul (trkA4_gaussExp_continuous σ)

/-- Integrability of a real Gaussian exponential on `Pos` for positive rate `b`. -/
lemma trkA4_integrable_rexp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Pos => Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Pos) (b := (b : ℂ)) hbC (0 : ℂ) (0 : Pos)
  have hre : Integrable (fun z : Pos =>
      RCLike.re (Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + (0 : ℂ) * ↑⟪(0 : Pos), z⟫))) volume :=
    hc.re
  refine hre.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [zero_mul, add_zero]
  have harg : -↑b * (‖z‖ : ℂ) ^ 2 = ((-(b * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, RCLike.re_to_complex, Complex.exp_ofReal_re]
  congr 1
  ring

/-- The Gaussian exponential is integrable for `σ > 0`. -/
lemma trkA4_integrable_gaussExp {σ : ℝ} (hσ : 0 < σ) :
    Integrable (trkA4_gaussExp σ) volume := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have h := trkA4_integrable_rexp_neg_mul_sq_norm (b := 1 / (2 * σ ^ 2)) hb
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [trkA4_gaussExp]

/-- The Gaussian exponential integral: `∫ exp(-|z|²/(2σ²)) = (2πσ²)^{3/2}`. -/
lemma trkA4_integral_gaussExp {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : Pos, trkA4_gaussExp σ z = (2 * Real.pi * σ ^ 2) ^ (3 / 2 : ℝ) := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos)
    (b := 1 / (2 * σ ^ 2)) hb
  have hdim : Module.finrank ℝ Pos = 3 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  rw [hdim] at h
  have hbase : Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 := by
    field_simp [hσ.ne']
  rw [hbase] at h
  simpa [trkA4_gaussExp] using h

/-- The normalised Gaussian density integrates to `1`. -/
lemma trkA4_integral_gaussDensity {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : Pos, trkA4_gaussDensity σ z = 1 := by
  have hnorm := trkA4_gaussNorm_pos hσ
  unfold trkA4_gaussDensity
  rw [MeasureTheory.integral_const_mul,
    trkA4_integral_gaussExp hσ]
  unfold trkA4_gaussNorm
  rw [← Real.rpow_add (by positivity)]
  norm_num

/-- Elementary pointwise Gaussian decay bound:
`r exp(-b r²) ≤ b^{-1/2} exp(-(b/2) r²)` for `b > 0`, `r ≥ 0`. -/
lemma trkA4_mul_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) {r : ℝ} :
    r * Real.exp (-b * r ^ 2) ≤
      (1 / Real.sqrt b) * Real.exp (-(b / 2) * r ^ 2) := by
  have hsqr : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hsqr_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsq : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  -- `r √b ≤ 1 + (b/2) r² ≤ exp((b/2) r²)`
  have hlin : r * Real.sqrt b ≤ 1 + (b / 2) * r ^ 2 := by
    have hsq0 : 0 ≤ (r * Real.sqrt b - 1) ^ 2 := sq_nonneg _
    nlinarith [hsq, hsq0]
  have hexp1 : (1 : ℝ) + (b / 2) * r ^ 2 ≤ Real.exp ((b / 2) * r ^ 2) := by
    have := Real.add_one_le_exp ((b / 2) * r ^ 2)
    linarith
  have hexp : r * Real.sqrt b ≤ Real.exp ((b / 2) * r ^ 2) := hlin.trans hexp1
  have htarget : r * Real.sqrt b * Real.exp (-(b / 2) * r ^ 2) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(b / 2) * r ^ 2)).le
    rw [← Real.exp_add] at hmul
    have hsum : (b / 2) * r ^ 2 + -(b / 2) * r ^ 2 = 0 := by ring
    rwa [hsum, Real.exp_zero] at hmul
  have hfac : 0 ≤ (1 / Real.sqrt b) * Real.exp (-(b / 2) * r ^ 2) := by positivity
  have hmul2 := mul_le_mul_of_nonneg_right htarget hfac
  have hrewrite : r * Real.sqrt b * Real.exp (-(b / 2) * r ^ 2) *
      ((1 / Real.sqrt b) * Real.exp (-(b / 2) * r ^ 2)) =
      r * Real.exp (-b * r ^ 2) := by
    field_simp [hsqr_pos.ne']
    congr 1
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc r * Real.exp (-b * r ^ 2)
      = r * Real.sqrt b * Real.exp (-(b / 2) * r ^ 2) *
          ((1 / Real.sqrt b) * Real.exp (-(b / 2) * r ^ 2)) := hrewrite.symm
    _ ≤ 1 * ((1 / Real.sqrt b) * Real.exp (-(b / 2) * r ^ 2)) := hmul2
    _ = (1 / Real.sqrt b) * Real.exp (-(b / 2) * r ^ 2) := by ring

/-- Derivative of the unnormalised Gaussian exponential. -/
lemma trkA4_gaussExp_hasFDerivAt {σ : ℝ} (hσ : 0 < σ) (y x : Pos) :
    HasFDerivAt (fun x : Pos => trkA4_gaussExp σ (x - y))
      ((-(σ ^ 2)⁻¹ * trkA4_gaussExp σ (x - y)) • innerSL ℝ (x - y)) x := by
  have hsub : HasFDerivAt (fun x : Pos => x - y) (ContinuousLinearMap.id ℝ Pos) x :=
    (hasFDerivAt_id x).sub_const y
  have hsq0 := hsub.norm_sq
  have hsq : HasFDerivAt (fun x : Pos => ‖x - y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - y)) x := by
    convert hsq0 using 1
    ext v
    simp
  have harg : HasFDerivAt
      (fun x : Pos => -(1 / (2 * σ ^ 2)) * ‖x - y‖ ^ 2)
      ((-(1 / (2 * σ ^ 2)) * 2) • innerSL ℝ (x - y)) x := by
    have h := hsq.const_mul (-(1 / (2 * σ ^ 2)))
    convert h using 1
    ext v
    simp [smul_eq_mul, mul_assoc]
  have hexp := harg.exp
  convert hexp using 1
  · funext z
    rfl
  · ext v
    simp only [trkA4_gaussExp, smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hcoef : -(1 / (2 * σ ^ 2)) * 2 = -(σ ^ 2)⁻¹ := by
      field_simp [hσ.ne']
    rw [hcoef]
    ring_nf

/-- Derivative of the normalised Gaussian density shifted by `y`. -/
lemma trkA4_gaussDensity_hasFDerivAt {σ : ℝ} (hσ : 0 < σ) (y x : Pos) :
    HasFDerivAt (fun x : Pos => trkA4_gaussDensity σ (x - y))
      (trkA4_gaussFDerivKernel σ (x - y)) x := by
  have hexp := trkA4_gaussExp_hasFDerivAt hσ y x
  have hmul := hexp.const_mul (trkA4_gaussNorm σ)
  convert hmul using 1
  · funext z
    rfl
  · unfold trkA4_gaussFDerivKernel
    rw [smul_smul]
    congr 1
    unfold trkA4_gaussDensity
    ring

/-- Derivative of the normalised Gaussian density at `z`. -/
lemma trkA4_gaussDensity_hasFDerivAt' {σ : ℝ} (hσ : 0 < σ) (z : Pos) :
    HasFDerivAt (trkA4_gaussDensity σ) (trkA4_gaussFDerivKernel σ z) z := by
  have h := trkA4_gaussDensity_hasFDerivAt hσ (0 : Pos) z
  simpa using h

/-- The derivative kernel at `z` is the transpose functional of the gradient vector. -/
lemma trkA4_gaussFDerivKernel_apply (σ : ℝ) (z v : Pos) :
    trkA4_gaussFDerivKernel σ z v = ⟪trkA4_gaussGradVec σ z, v⟫ := by
  simp [trkA4_gaussFDerivKernel, trkA4_gaussGradVec, innerSL_apply_apply, real_inner_smul_left]

/-- The derivative kernel and gradient vector have the same norm. -/
lemma trkA4_gaussFDerivKernel_norm_eq_gradVec {σ : ℝ} (hσ : 0 < σ) (z : Pos) :
    ‖trkA4_gaussFDerivKernel σ z‖ = ‖trkA4_gaussGradVec σ z‖ := by
  have hscalar : ‖-(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z‖ =
      (σ ^ 2)⁻¹ * trkA4_gaussDensity σ z := by
    have hnn : 0 ≤ (σ ^ 2)⁻¹ * trkA4_gaussDensity σ z := by
      have hd := trkA4_gaussDensity_nonneg hσ z
      positivity
    rw [show -(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z =
        -((σ ^ 2)⁻¹ * trkA4_gaussDensity σ z) by ring]
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
  unfold trkA4_gaussFDerivKernel trkA4_gaussGradVec
  rw [norm_smul, norm_smul, innerSL_apply_norm, hscalar]

/-- Explicit norm of the Gaussian gradient kernel:
`|∇g_σ(z)| = σ⁻² g_σ(z) |z|`. -/
lemma trkA4_gaussGradVec_norm {σ : ℝ} (hσ : 0 < σ) (z : Pos) :
    ‖trkA4_gaussGradVec σ z‖ = (σ ^ 2)⁻¹ * trkA4_gaussDensity σ z * ‖z‖ := by
  have hnn : 0 ≤ (σ ^ 2)⁻¹ * trkA4_gaussDensity σ z := by
    have hd := trkA4_gaussDensity_nonneg hσ z
    positivity
  have hscalar : ‖-(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z‖ =
      (σ ^ 2)⁻¹ * trkA4_gaussDensity σ z := by
    rw [show -(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z =
        -((σ ^ 2)⁻¹ * trkA4_gaussDensity σ z) by ring]
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
  unfold trkA4_gaussGradVec
  rw [norm_smul, hscalar]

/-- Pointwise bound for the Gaussian gradient kernel. -/
lemma trkA4_gaussGradVec_norm_le {σ : ℝ} (hσ : 0 < σ) (z : Pos) :
    ‖trkA4_gaussGradVec σ z‖ ≤
      (trkA4_gaussNorm σ * (Real.sqrt 2 / σ)) *
        Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hineq := trkA4_mul_exp_neg_mul_sq_le hb (r := ‖z‖)
  have hnorm := trkA4_gaussNorm_pos hσ
  have hcoef_nn : 0 ≤ (σ ^ 2)⁻¹ * trkA4_gaussNorm σ := by positivity
  rw [trkA4_gaussGradVec_norm hσ z]
  unfold trkA4_gaussDensity trkA4_gaussExp
  have hrewrite : (σ ^ 2)⁻¹ * (trkA4_gaussNorm σ *
        Real.exp (-(1 / (2 * σ ^ 2)) * ‖z‖ ^ 2)) * ‖z‖ =
      ((σ ^ 2)⁻¹ * trkA4_gaussNorm σ) *
        (‖z‖ * Real.exp (-(1 / (2 * σ ^ 2)) * ‖z‖ ^ 2)) := by ring
  rw [hrewrite]
  have hstep := mul_le_mul_of_nonneg_left hineq hcoef_nn
  refine hstep.trans_eq ?_
  -- identify `1 / sqrt b = sqrt 2 * σ` and `b/2 = 1/(4σ²)`
  have hsqrt : 1 / Real.sqrt (1 / (2 * σ ^ 2)) = Real.sqrt 2 * σ := by
    have hpos1 : 0 ≤ 1 / Real.sqrt (1 / (2 * σ ^ 2)) := by positivity
    have hpos2 : 0 ≤ Real.sqrt 2 * σ := by positivity
    apply (sq_eq_sq₀ hpos1 hpos2).mp
    have hleft : (1 / Real.sqrt (1 / (2 * σ ^ 2))) ^ 2 = 2 * σ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      field_simp [hσ.ne']
    have hright : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hleft, hright]
  rw [hsqrt]
  have hpow_arg : -(1 / (2 * σ ^ 2) / 2) * ‖z‖ ^ 2 =
      -(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2 := by
    field_simp [hσ.ne']
    ring
  rw [hpow_arg]
  field_simp [hσ.ne']

/-- Real `L¹` bound for the Gaussian gradient kernel: `∫ |∇g_σ| ≤ 4/σ`. -/
lemma trkA4_integral_norm_gaussGradVec_le {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : Pos, ‖trkA4_gaussGradVec σ z‖ ≤ 4 / σ := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  let M : ℝ := trkA4_gaussNorm σ * (Real.sqrt 2 / σ)
  let b2 : ℝ := 1 / (4 * σ ^ 2)
  have hb2 : 0 < b2 := by positivity
  have hdom_int : Integrable (fun z : Pos => M * Real.exp (-b2 * ‖z‖ ^ 2)) volume :=
    (trkA4_integrable_rexp_neg_mul_sq_norm hb2).const_mul M
  have hgrad_cont : Continuous (fun z : Pos => ‖trkA4_gaussGradVec σ z‖) := by
    unfold trkA4_gaussGradVec
    have hsc : Continuous (fun z : Pos => -(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z) :=
      continuous_const.mul (trkA4_gaussDensity_continuous σ)
    exact continuous_norm.comp (hsc.smul continuous_id)
  have hbound : ∀ z : Pos, ‖trkA4_gaussGradVec σ z‖ ≤ M * Real.exp (-b2 * ‖z‖ ^ 2) := by
    intro z
    have h := trkA4_gaussGradVec_norm_le hσ z
    simpa [M, b2, mul_assoc] using h
  have hint_norm : Integrable (fun z : Pos => ‖trkA4_gaussGradVec σ z‖) volume := by
    refine hdom_int.mono' hgrad_cont.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound z
  have hmono := integral_mono hint_norm hdom_int hbound
  have hdom_eval : ∫ z : Pos, M * Real.exp (-b2 * ‖z‖ ^ 2) ∂volume =
      M * (Real.pi / b2) ^ (3 / 2 : ℝ) := by
    rw [MeasureTheory.integral_const_mul M (fun z : Pos => Real.exp (-b2 * ‖z‖ ^ 2))]
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) (b := b2) hb2
    have hdim : Module.finrank ℝ Pos = 3 := by
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
      exact finrank_euclideanSpace_fin
    rw [hdim] at h
    rw [h]
    norm_num
  have hcalc : M * (Real.pi / b2) ^ (3 / 2 : ℝ) = 4 / σ := by
    dsimp [M, b2]
    have hbase_pos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    have hb2eq : Real.pi / (1 / (4 * σ ^ 2)) = 4 * Real.pi * σ ^ 2 := by
      field_simp [hσ.ne']
    rw [hb2eq]
    have hsplit : (4 * Real.pi * σ ^ 2) ^ (3 / 2 : ℝ) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * (2 * Real.pi * σ ^ 2) ^ (3 / 2 : ℝ) := by
      have h4 : 4 * Real.pi * σ ^ 2 = 2 * (2 * Real.pi * σ ^ 2) := by ring
      rw [h4, Real.mul_rpow (by norm_num) hbase_pos.le]
    rw [hsplit]
    unfold trkA4_gaussNorm
    have hnormpow : (2 * Real.pi * σ ^ 2) ^ (-(3 / 2 : ℝ)) *
        (2 * Real.pi * σ ^ 2) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hbase_pos]
      norm_num
    have h2rpow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      have hadd : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hadd, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [h2rpow]
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2nz : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hσ.ne', hnormpow, hsqrt2nz]
    nlinarith [hsqrt2]
  calc ∫ z : Pos, ‖trkA4_gaussGradVec σ z‖ ∂volume ≤
      ∫ z : Pos, M * Real.exp (-b2 * ‖z‖ ^ 2) ∂volume := hmono
    _ = 4 / σ := by rw [hdom_eval, hcalc]

/-- The Gaussian gradient kernel is integrable in norm on `Pos`. -/
lemma trkA4_integrable_norm_gaussGradVec {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : Pos => ‖trkA4_gaussGradVec σ z‖) volume := by
  have hb2 : 0 < 1 / (4 * σ ^ 2) := by positivity
  have hdom_int : Integrable (fun z : Pos =>
      (trkA4_gaussNorm σ * (Real.sqrt 2 / σ)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2))
      volume := (trkA4_integrable_rexp_neg_mul_sq_norm hb2).const_mul _
  have hgrad_cont : Continuous (fun z : Pos => ‖trkA4_gaussGradVec σ z‖) := by
    unfold trkA4_gaussGradVec
    have hsc : Continuous (fun z : Pos => -(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z) :=
      continuous_const.mul (trkA4_gaussDensity_continuous σ)
    exact continuous_norm.comp (hsc.smul continuous_id)
  refine hdom_int.mono' hgrad_cont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact trkA4_gaussGradVec_norm_le hσ z

/-- Radial-density representation of the Gaussian gradient kernel:
`∇g_σ(z) = (radial density) • (radial unit direction)`. -/
lemma trkA4_gaussGradVec_eq_radial (σ : ℝ) (z : Pos) :
    trkA4_gaussGradVec σ z =
      trkA4_gaussRadialDensity σ z • trkA4_radialDirection z := by
  unfold trkA4_gaussGradVec trkA4_gaussRadialDensity trkA4_gaussRadialProfile
    trkA4_radialDirection trkA4_gaussDensity trkA4_gaussExp
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp only [hz, ite_false]
    rw [smul_smul]
    have hscalar : -(‖z‖ / σ ^ 2) * trkA4_gaussNorm σ *
        Real.exp (-(1 / (2 * σ ^ 2)) * ‖z‖ ^ 2) * ‖z‖⁻¹ =
        -(σ ^ 2)⁻¹ * (trkA4_gaussNorm σ *
          Real.exp (-(1 / (2 * σ ^ 2)) * ‖z‖ ^ 2)) := by
      field_simp [hnorm]
    rw [hscalar]

/-- Continuity of `z ↦ innerSL ℝ z` as a dual-valued map. -/
lemma trkA4_continuous_innerSL : Continuous (fun z : Pos => innerSL ℝ z) := by
  have hcont : Continuous (innerSL ℝ : Pos →L[ℝ] (Pos →L[ℝ] ℝ)) :=
    ContinuousLinearMap.continuous _
  simpa using hcont

/-- Continuity of the Gaussian derivative kernel in `z`. -/
lemma trkA4_gaussFDerivKernel_continuous (σ : ℝ) :
    Continuous (fun z : Pos => trkA4_gaussFDerivKernel σ z) := by
  unfold trkA4_gaussFDerivKernel
  have hsc : Continuous (fun z : Pos => -(σ ^ 2)⁻¹ * trkA4_gaussDensity σ z) :=
    continuous_const.mul (trkA4_gaussDensity_continuous σ)
  exact hsc.smul trkA4_continuous_innerSL

/-- Joint continuity of `(x,y) ↦ D_x g_σ(x-y)` on `Pos × Pos`. -/
lemma trkA4_gaussFDerivKernel_continuous_prod (σ : ℝ) :
    Continuous (fun p : Pos × Pos => trkA4_gaussFDerivKernel σ (p.1 - p.2)) := by
  exact (trkA4_gaussFDerivKernel_continuous σ).comp (continuous_fst.sub continuous_snd)

/-- Joint measurability of the Gaussian kernel derivative `(x,y) ↦ D_x g_σ(x-y)`. -/
lemma trkA4_gaussFDerivKernel_measurable_prod (σ : ℝ) :
    Measurable (fun p : Pos × Pos => trkA4_gaussFDerivKernel σ (p.1 - p.2)) :=
  (trkA4_gaussFDerivKernel_continuous_prod σ).measurable

/-- Joint `AEMeasurable` version of the Gaussian kernel derivative on a product measure. -/
lemma trkA4_gaussFDerivKernel_aemeasurable_prod (σ : ℝ) (μ : Measure Pos) :
    AEMeasurable (fun p : Pos × Pos => trkA4_gaussFDerivKernel σ (p.1 - p.2))
      (volume.prod μ) :=
  (trkA4_gaussFDerivKernel_measurable_prod σ).aemeasurable

/-- Joint continuity of `(x,y) ↦ ∇g_σ(x-y)`. -/
lemma trkA4_gaussGradVec_continuous_prod (σ : ℝ) :
    Continuous (fun p : Pos × Pos => trkA4_gaussGradVec σ (p.1 - p.2)) := by
  unfold trkA4_gaussGradVec
  have hsc : Continuous (fun p : Pos × Pos => -(σ ^ 2)⁻¹ * trkA4_gaussDensity σ (p.1 - p.2)) :=
    continuous_const.mul ((trkA4_gaussDensity_continuous σ).comp
      (continuous_fst.sub continuous_snd))
  exact hsc.smul (continuous_fst.sub continuous_snd)

end VPFPChaos.Tracking.A4
