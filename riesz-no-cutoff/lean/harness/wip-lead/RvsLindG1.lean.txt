module

public import RieszChaos.ProofsB.BrownianExistence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace RieszChaos.ProofsB

lemma g1_pdf_eq (t : ℝ) :
    gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * rexp (-(t ^ 2) / 2) := by
  unfold gaussianPDFReal
  norm_num

/-- Derivative of the standard Gaussian density. -/
lemma g1_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => gaussianPDFReal 0 1 x) (-t * gaussianPDFReal 0 1 t) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
    have := ((hasDerivAt_pow 2 t).neg).div_const 2
    convert this using 1
    ring
  have h2 := (h1.exp).const_mul ((√(2 * π))⁻¹)
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x)
      = fun x : ℝ => (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) := funext g1_pdf_eq
  rw [e, g1_pdf_eq t]
  convert h2 using 1
  ring

lemma g1_integrable_four : Integrable (fun t : ℝ => t ^ 4 * gaussianPDFReal 0 1 t) := by
  have hW := RieszChaos.ProofsB.Wiener.integrable_pow_four_gaussianReal 1
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hW
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hW
  refine hW.congr (ae_of_all _ fun t => ?_)
  simp only [toReal_gaussianPDF, smul_eq_mul]
  ring

lemma g1_pow_le (t : ℝ) {k : ℕ} (hk : k ≤ 4) : |t| ^ k ≤ 1 + t ^ 4 := by
  have h4 : 0 ≤ t ^ 4 := by positivity
  rcases le_total |t| 1 with h1 | h1
  · have : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) h1
    linarith
  · have h5 : |t| ^ k ≤ |t| ^ 4 := pow_le_pow_right₀ h1 hk
    have e : |t| ^ 4 = t ^ 4 := Even.pow_abs ⟨2, rfl⟩ t
    linarith

lemma g1_integrable {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun t : ℝ => t ^ k * gaussianPDFReal 0 1 t) := by
  have hpdf : Integrable (fun t : ℝ => gaussianPDFReal 0 1 t) := integrable_gaussianPDFReal 0 1
  have hsum : Integrable (fun t : ℝ => (1 + t ^ 4) * gaussianPDFReal 0 1 t) :=
    (hpdf.add g1_integrable_four).congr (ae_of_all _ fun t => by
      show gaussianPDFReal 0 1 t + t ^ 4 * gaussianPDFReal 0 1 t = _
      ring)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ k * gaussianPDFReal 0 1 t) volume :=
    (((measurable_id.pow_const k)).aestronglyMeasurable).mul hpdf.aestronglyMeasurable
  refine hsum.mono' hmeas (ae_of_all _ fun t => ?_)
  have hp : 0 ≤ gaussianPDFReal 0 1 t := by
    unfold gaussianPDFReal; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_pow]
  exact mul_le_mul_of_nonneg_right (g1_pow_le t hk) hp

/-- Integration by parts against the Gaussian density. -/
lemma g1_ibp (u u' : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hI1 : Integrable (fun t => u t * (-t * gaussianPDFReal 0 1 t)))
    (hI2 : Integrable (fun t => u' t * gaussianPDFReal 0 1 t))
    (hI3 : Integrable (fun t => u t * gaussianPDFReal 0 1 t)) :
    ∫ t, u t * (-t * gaussianPDFReal 0 1 t) = -∫ t, u' t * gaussianPDFReal 0 1 t :=
  integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => hu t) (fun t _ => g1_deriv t)
    hI1 hI2 hI3

lemma g1_sq : ∫ t, t ^ 2 * gaussianPDFReal 0 1 t = 1 := by
  have hI1 : Integrable (fun t : ℝ => t * (-t * gaussianPDFReal 0 1 t)) :=
    (g1_integrable (k := 2) (by norm_num)).neg.congr (ae_of_all _ fun t => by
      show -(t ^ 2 * gaussianPDFReal 0 1 t) = t * (-t * gaussianPDFReal 0 1 t)
      ring)
  have hI2 : Integrable (fun t : ℝ => (fun _ : ℝ => (1 : ℝ)) t * gaussianPDFReal 0 1 t) := by
    simpa using g1_integrable (k := 0) (by norm_num)
  have hI3 : Integrable (fun t : ℝ => t * gaussianPDFReal 0 1 t) := by
    simpa using g1_integrable (k := 1) (by norm_num)
  have h : ∫ t, t * (-t * gaussianPDFReal 0 1 t) = -∫ t, (1 : ℝ) * gaussianPDFReal 0 1 t :=
    g1_ibp (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t) hI1 hI2 hI3
  have A : ∫ t, t * (-t * gaussianPDFReal 0 1 t) = -∫ t, t ^ 2 * gaussianPDFReal 0 1 t := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have B : ∫ t, (1 : ℝ) * gaussianPDFReal 0 1 t = 1 := by
    simp only [one_mul]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  linarith

lemma g1_four : ∫ t, t ^ 4 * gaussianPDFReal 0 1 t = 3 := by
  have hI1 : Integrable (fun t : ℝ => t ^ 3 * (-t * gaussianPDFReal 0 1 t)) :=
    (g1_integrable (k := 4) (by norm_num)).neg.congr (ae_of_all _ fun t => by
      show -(t ^ 4 * gaussianPDFReal 0 1 t) = t ^ 3 * (-t * gaussianPDFReal 0 1 t)
      ring)
  have hI2 : Integrable (fun t : ℝ => 3 * t ^ 2 * gaussianPDFReal 0 1 t) :=
    (g1_integrable (k := 2) (by norm_num)).const_mul 3 |>.congr (ae_of_all _ fun t => by
      show 3 * (t ^ 2 * gaussianPDFReal 0 1 t) = 3 * t ^ 2 * gaussianPDFReal 0 1 t
      ring)
  have hI3 : Integrable (fun t : ℝ => t ^ 3 * gaussianPDFReal 0 1 t) :=
    g1_integrable (k := 3) (by norm_num)
  have h : ∫ t, t ^ 3 * (-t * gaussianPDFReal 0 1 t) = -∫ t, 3 * t ^ 2 * gaussianPDFReal 0 1 t :=
    g1_ibp (fun t => t ^ 3) (fun t => 3 * t ^ 2)
      (fun t => by
        have := hasDerivAt_pow 3 t
        convert this using 1) hI1 hI2 hI3
  have A : ∫ t, t ^ 3 * (-t * gaussianPDFReal 0 1 t) = -∫ t, t ^ 4 * gaussianPDFReal 0 1 t := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have B : ∫ t, 3 * t ^ 2 * gaussianPDFReal 0 1 t = 3 * ∫ t, t ^ 2 * gaussianPDFReal 0 1 t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [g1_sq] at B
  linarith

/-- The fourth moment of the standard Gaussian is `3` (so `gaussFourth = 3`). -/
lemma gaussFourth_eq_three : Wiener.gaussFourth = 3 := by
  unfold Wiener.gaussFourth
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  rw [← g1_four]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [smul_eq_mul]; ring)

end RieszChaos.ProofsB
