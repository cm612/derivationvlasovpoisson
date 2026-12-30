module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace RieszChaos.ProofsB

/-! # One-dimensional Gaussian exponential integrals (G3 building block) -/

/-- Lebesgue integral of `exp(-(c/2) x² + b x)` over `ℝ`, for `c > 0`. -/
lemma rvs_int_exp_quad_volume (c b : ℝ) (hc : 0 < c) :
    ∫ x : ℝ, rexp (-(c / 2) * x ^ 2 + b * x) = rexp (b ^ 2 / (2 * c)) * √(2 * π / c) := by
  have h1 : ∀ x : ℝ, rexp (-(c / 2) * x ^ 2 + b * x)
      = rexp (b ^ 2 / (2 * c)) * rexp (-(c / 2) * (x - b / c) ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  have h2 := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => rexp (-(c / 2) * x ^ 2))
    (b / c)
  rw [h2, integral_gaussian]
  congr 1
  field_simp

/-- Integrability of `exp(-(c/2) x² + b x)` over `ℝ`, for `c > 0`. -/
lemma rvs_integrable_exp_quad_volume (c b : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ => rexp (-(c / 2) * x ^ 2 + b * x)) := by
  have h1 : ∀ x : ℝ, rexp (-(c / 2) * x ^ 2 + b * x)
      = rexp (b ^ 2 / (2 * c)) * rexp (-(c / 2) * (x - b / c) ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h1]
  refine Integrable.const_mul ?_ _
  have h3 : Integrable (fun x : ℝ => rexp (-(c / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  exact h3.comp_sub_right (b / c)

/-- The standard Gaussian density at `x`, written with `x ^ 2`. -/
lemma rvs_gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal]

/-- Expectation under `N(0,1)` of `exp(-(λ/2) x² + b x)`, for `λ > -1`:
`(1+λ)^(-1/2) exp(b²/(2(1+λ)))`. -/
lemma rvs_gauss_one_dim (lam b : ℝ) (hlam : -1 < lam) :
    ∫ x, rexp (-(lam / 2) * x ^ 2 + b * x) ∂(gaussianReal 0 1)
      = (1 + lam) ^ (-(1 / 2) : ℝ) * rexp (b ^ 2 / (2 * (1 + lam))) := by
  have hc : 0 < 1 + lam := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • rexp (-(lam / 2) * x ^ 2 + b * x)
      = (√(2 * π))⁻¹ * rexp (-((1 + lam) / 2) * x ^ 2 + b * x) := by
    intro x
    rw [rvs_gaussianPDFReal_std, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h1]
  rw [integral_const_mul, rvs_int_exp_quad_volume _ _ hc]
  have hpi : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hr : (1 + lam) ^ (-(1 / 2) : ℝ) = (√(1 + lam))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hc.le]
  have hsq : √(2 * π / (1 + lam)) = √(2 * π) * (1 + lam) ^ (-(1 / 2) : ℝ) := by
    rw [hr, Real.sqrt_div' _ hc.le, div_eq_mul_inv]
  rw [hsq]
  field_simp

end RieszChaos.ProofsB
