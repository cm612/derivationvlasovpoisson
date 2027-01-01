module

public import VPFPChaos.Infra.Dynkin.Moments
public import VPFPChaos.Tracking.A4.GaussianKernel
public import VPFPChaos.Tracking.A4.KernelGlobal
public import VPFPChaos.Tracking.A4.RadialDensity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A4 U2 Gaussian inputs: the explicit Gaussian density of `gaussPos`

This file proves that the centred Gaussian law `gaussPos h` on `Pos = ℝ³`
(with covariance `h I`) has characteristic function `exp(-h |t|² / 2)` and the
explicit normalised density `trkA4_gaussDensity (√h)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal RealInnerProductSpace

/-- Characteristic function of `gaussPos h`: `exp(-h |t|² / 2)`. -/
lemma trkA4_gaussPos_charFun (h : ℝ≥0) (t : Pos) :
    charFun (VPFPChaos.Dynkin.gaussPos h) t =
      Complex.exp (-((h : ℝ) * ‖t‖ ^ 2) / 2) := by
  rw [charFun_apply]
  have hmap : VPFPChaos.Dynkin.gaussPos h =
      (stdGaussian Pos).map (fun z : Pos => Real.sqrt h • z) := rfl
  rw [hmap]
  have hmeas_scale : Measurable (fun z : Pos => Real.sqrt h • z) :=
    (continuous_const_smul (Real.sqrt h)).measurable
  have hmeas_exp : Measurable (fun y : Pos => Complex.exp (↑(inner ℝ y t) * Complex.I)) := by
    fun_prop
  rw [integral_map hmeas_scale.aemeasurable hmeas_exp.aestronglyMeasurable]
  have hinner : ∀ z : Pos, inner ℝ (Real.sqrt h • z) t = inner ℝ z (Real.sqrt h • t) := by
    intro z
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hinner]
  rw [← charFun_apply (μ := stdGaussian Pos) (Real.sqrt h • t), charFun_stdGaussian]
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  norm_cast
  rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg h)]

/-- For `σ > 0`, the measure with density `trkA4_gaussDensity σ` has characteristic
function `exp(-σ² |t|² / 2)`. -/
lemma trkA4_gaussDensity_measure_charFun {σ : ℝ} (hσ : 0 < σ) (t : Pos) :
    charFun (volume.withDensity
      (fun x : Pos => ENNReal.ofReal (trkA4_gaussDensity σ x))) t =
      Complex.exp (-((σ ^ 2) * ‖t‖ ^ 2) / 2) := by
  rw [charFun_apply]
  have hmeas_dens : Measurable (fun x : Pos => ENNReal.ofReal (trkA4_gaussDensity σ x)) :=
    ENNReal.measurable_ofReal.comp (trkA4_gaussDensity_continuous σ).measurable
  have hlt : ∀ᵐ x ∂(volume : Measure Pos),
      ENNReal.ofReal (trkA4_gaussDensity σ x) < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens hlt]
  have hcongr : ∀ x : Pos,
      (ENNReal.ofReal (trkA4_gaussDensity σ x)).toReal •
        Complex.exp (↑(inner ℝ x t) * Complex.I) =
      (trkA4_gaussDensity σ x : ℂ) * Complex.exp (↑(inner ℝ t x) * Complex.I) := by
    intro x
    rw [ENNReal.toReal_ofReal (trkA4_gaussDensity_nonneg hσ x), Complex.real_smul,
      real_inner_comm]
  simp_rw [hcongr]
  -- write the normalized density times the character as a Gaussian Fourier integral
  let b : ℂ := ((1 / (2 * σ ^ 2) : ℝ) : ℂ)
  have hb : 0 < b.re := by
    dsimp [b]
    have hpos : 0 < 1 / (2 * σ ^ 2) := by positivity
    exact (Complex.ofReal_re _).trans_gt hpos
  have hfun : ∀ x : Pos,
      (trkA4_gaussDensity σ x : ℂ) * Complex.exp (↑(inner ℝ t x) * Complex.I) =
        (trkA4_gaussNorm σ : ℂ) *
          Complex.exp (-b * (↑‖x‖ : ℂ) ^ 2 + Complex.I * ↑(inner ℝ t x)) := by
    intro x
    have hexp : (trkA4_gaussDensity σ x : ℂ) =
        (trkA4_gaussNorm σ : ℂ) *
          Complex.exp (-b * (↑‖x‖ : ℂ) ^ 2) := by
      unfold trkA4_gaussDensity trkA4_gaussExp
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      dsimp [b]
      push_cast
      ring
    rw [hexp]
    calc (trkA4_gaussNorm σ : ℂ) * Complex.exp (-b * (↑‖x‖ : ℂ) ^ 2) *
          Complex.exp (↑(inner ℝ t x) * Complex.I)
        = (trkA4_gaussNorm σ : ℂ) *
            (Complex.exp (-b * (↑‖x‖ : ℂ) ^ 2) *
              Complex.exp (↑(inner ℝ t x) * Complex.I)) := by ring
      _ = (trkA4_gaussNorm σ : ℂ) *
            Complex.exp (-b * (↑‖x‖ : ℂ) ^ 2 + Complex.I * ↑(inner ℝ t x)) := by
          rw [← Complex.exp_add]
          congr 2
          ring
  simp_rw [hfun]
  rw [integral_const_mul]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I t]
  -- simplify the resulting constants and exponent
  have hdim : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  -- evaluate `(π / b) ^ (3/2)` in terms of `trkA4_gaussNorm σ`
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hre : b.re = 1 / (2 * σ ^ 2) := by
      dsimp [b]
    rw [hb0] at hre
    simp only [Complex.zero_re] at hre
    have hpos : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
    linarith
  have hpi_b : Real.pi / b = ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) := by
    dsimp [b]
    have hσne : σ ≠ 0 := hσ.ne'
    have hc : ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : (2 * Real.pi * σ ^ 2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    rw [Complex.ofReal_div]
    -- use `field_simp`
    push_cast
    field_simp [hσne, Complex.ofReal_ne_zero.mpr (by positivity : (Real.pi : ℝ) ≠ 0)]
  let x : ℝ := 2 * Real.pi * σ ^ 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hnorm_rpow : trkA4_gaussNorm σ * x ^ (3 / 2 : ℝ) = 1 := by
    unfold trkA4_gaussNorm
    dsimp [x]
    rw [← Real.rpow_add hx_pos]
    norm_num
  have hcpow : (x : ℂ) ^ ((3 / 2 : ℝ) : ℂ) = ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hx_pos.le (3 / 2 : ℝ)).symm
  have hnorm_rpowC : (trkA4_gaussNorm σ : ℂ) *
      ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hnorm_rpow, Complex.ofReal_one]
  have h32 : ((3 : ℕ) : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have hpi_b' : (Real.pi : ℂ) / b = (x : ℂ) := by simpa [x] using hpi_b
  rw [hpi_b', h32, hcpow]
  have hexp_arg : Complex.I ^ 2 * (↑‖t‖ : ℂ) ^ 2 / (4 * b) =
      -(((σ ^ 2) * ‖t‖ ^ 2 : ℝ) : ℂ) / 2 := by
    dsimp [b]
    rw [Complex.I_sq]
    have hσne : σ ≠ 0 := hσ.ne'
    push_cast
    field_simp [hσne]
    ring
  have hrhs : -(((σ ^ 2) * ‖t‖ ^ 2 : ℝ) : ℂ) / 2 =
      -((σ : ℂ) ^ 2 * (↑‖t‖ : ℂ) ^ 2) / 2 := by push_cast; ring
  rw [hexp_arg, hrhs]
  calc (trkA4_gaussNorm σ : ℂ) *
        (((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-((σ : ℂ) ^ 2 * (↑‖t‖ : ℂ) ^ 2) / 2))
      = ((trkA4_gaussNorm σ : ℂ) *
          ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (-((σ : ℂ) ^ 2 * (↑‖t‖ : ℂ) ^ 2) / 2) := by ring
    _ = Complex.exp (-((σ : ℂ) ^ 2 * (↑‖t‖ : ℂ) ^ 2) / 2) := by
        rw [hnorm_rpowC, one_mul]

/-- Integrability of the normalised Gaussian density on `Pos`. -/
lemma trkA4_gaussDensity_integrable {σ : ℝ} (hσ : 0 < σ) :
    Integrable (trkA4_gaussDensity σ) volume := by
  unfold trkA4_gaussDensity
  exact (trkA4_integrable_gaussExp hσ).const_mul (trkA4_gaussNorm σ)

/-- The normalised Gaussian density has total Lebesgue integral `1`. -/
lemma trkA4_lintegral_gaussDensity_eq_one {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ x : Pos, ENNReal.ofReal (trkA4_gaussDensity σ x) ∂volume) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (trkA4_gaussDensity_integrable hσ)
    (Filter.Eventually.of_forall fun x => trkA4_gaussDensity_nonneg hσ x),
    trkA4_integral_gaussDensity hσ, ENNReal.ofReal_one]

/-- The measure with density `trkA4_gaussDensity σ` is a probability measure. -/
lemma trkA4_isProbabilityMeasure_gaussDensity_measure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (volume.withDensity
      (fun x : Pos => ENNReal.ofReal (trkA4_gaussDensity σ x))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      trkA4_lintegral_gaussDensity_eq_one hσ]

/-- The Gaussian law `gaussPos h` has the explicit normalised density
`trkA4_gaussDensity (√h)` for `h > 0`. -/
theorem trkA4_gaussPos_eq_withDensity {h : ℝ≥0} (hh : 0 < h) :
    VPFPChaos.Dynkin.gaussPos h = volume.withDensity
      (fun x : Pos => ENNReal.ofReal (trkA4_gaussDensity (Real.sqrt (h : ℝ)) x)) := by
  have hσpos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hh)
  have : IsProbabilityMeasure (volume.withDensity
      (fun x : Pos => ENNReal.ofReal (trkA4_gaussDensity (Real.sqrt (h : ℝ)) x))) :=
    trkA4_isProbabilityMeasure_gaussDensity_measure hσpos
  refine Measure.ext_of_charFun ?_
  funext t
  rw [trkA4_gaussPos_charFun h t, trkA4_gaussDensity_measure_charFun hσpos t]
  congr 2
  have hsqc : ((Real.sqrt (h : ℝ) : ℂ)) ^ 2 = ((h : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (NNReal.coe_nonneg h)]
  rw [hsqc]
