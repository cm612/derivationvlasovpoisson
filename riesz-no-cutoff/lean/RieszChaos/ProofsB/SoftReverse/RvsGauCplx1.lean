module

public import RieszChaos.ProofsB.SoftReverse.RvsGauOne
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Algebra behind the complex Gaussian integral: `(√(2π))⁻¹ (π/(-b))^(1/2) = (1-2aI)^(-1/2)`
with `b = -1/2 + aI`. -/
lemma rvs_cpow_gauss_alg (a : ℝ) :
    ((√(2 * π) : ℝ) : ℂ)⁻¹ * ((π : ℂ) / -((-1 / 2 : ℂ) + (a : ℂ) * I)) ^ (1 / 2 : ℂ)
      = (1 - 2 * (a : ℂ) * I) ^ (-(1 / 2 : ℂ)) := by
  have hw : (1 - 2 * (a : ℂ) * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    simp
  have hwne : (1 - 2 * (a : ℂ) * I) ≠ 0 := slitPlane_ne_zero hw
  have harg : (1 - 2 * (a : ℂ) * I).arg ≠ π := slitPlane_arg_ne_pi hw
  have hD : -((-1 / 2 : ℂ) + (a : ℂ) * I) ≠ 0 := by
    intro h0
    apply hwne
    linear_combination (2 : ℂ) * h0
  have e1 : (π : ℂ) / -((-1 / 2 : ℂ) + (a : ℂ) * I)
      = ((2 * π : ℝ) : ℂ) * (1 - 2 * (a : ℂ) * I)⁻¹ := by
    rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hwne, div_mul_eq_mul_div, eq_div_iff hD]
    push_cast
    ring
  have e2 : (((2 * π : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * π) : ℝ) : ℂ) := by
    have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h3, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  have hne : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [e1, ofReal_mul_cpow (by positivity), inv_cpow _ _ harg, cpow_neg, e2, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

/-- Complex Gaussian integral `E exp(i a x²) = (1 - 2 i a)^(-1/2)` for `x ~ N(0,1)`, `a ∈ ℝ`. -/
lemma rvs_cgauss1 (a : ℝ) :
    ∫ x, cexp (((a * x ^ 2 : ℝ) : ℂ) * I) ∂(gaussianReal 0 1)
      = (1 - 2 * (a : ℂ) * I) ^ (-(1 / 2 : ℂ)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x • cexp (((a * x ^ 2 : ℝ) : ℂ) * I)
      = ((√(2 * π) : ℝ) : ℂ)⁻¹ * cexp (((-1 / 2 : ℂ) + (a : ℂ) * I) * (x : ℂ) ^ 2 + 0 * (x : ℂ) + 0) := by
    intro x
    have hc : cexp (((-1 / 2 : ℂ) + (a : ℂ) * I) * (x : ℂ) ^ 2 + 0 * (x : ℂ) + 0)
        = cexp (((-(x ^ 2) / 2 : ℝ) : ℂ)) * cexp (((a * x ^ 2 : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hc, Complex.real_smul, rvs_gaussianPDFReal_std, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_inv]
    ring
  simp_rw [hpt]
  have hb : ((-1 / 2 : ℂ) + (a : ℂ) * I).re < 0 := by norm_num
  rw [integral_const_mul, integral_cexp_quadratic hb 0 0]
  rw [show (0 : ℂ) - 0 ^ 2 / (4 * ((-1 / 2 : ℂ) + (a : ℂ) * I)) = 0 by ring, Complex.exp_zero,
    mul_one]
  exact rvs_cpow_gauss_alg a

end RieszChaos.ProofsB
