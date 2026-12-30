module

public import RieszChaos.Infra.SecondChaos

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RieszChaos.ProofsB

/-- The Laplace transform of a centered square of a standard normal variable. -/
theorem varSup_laplace_scalar (a : ℝ) (ha : 0 < 1 + a) :
    Integrable (fun x : ℝ => Real.exp (-(1 / 2) * a * (x ^ 2 - 1))) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (-(1 / 2) * a * (x ^ 2 - 1)) ∂gaussianReal 0 1) =
        Real.exp ((1 / 2) * (a - Real.log (1 + a))) := by
  let b := (1 + a) / 2
  let K := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (a / 2)
  let g := fun x : ℝ => Real.exp (-(1 / 2) * a * (x ^ 2 - 1))
  have hb : 0 < b := div_pos ha (by norm_num)
  have hterm (x : ℝ) :
      gaussianPDFReal 0 1 x • g x = K * Real.exp (-b * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, g, K]
    rw [mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add,
      mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  change Integrable g (gaussianReal 0 1) ∧
    (∫ x, g x ∂gaussianReal 0 1) = Real.exp ((1 / 2) * (a - Real.log (1 + a)))
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp_rw [toReal_gaussianPDF, hterm]
    exact (integrable_exp_neg_mul_sq hb).const_mul K
  · rw [integral_gaussianReal_eq_integral_smul hv]
    simp_rw [hterm]
    rw [integral_const_mul, integral_gaussian]
    have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi) / Real.sqrt (1 + a) := by
      rw [← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
      congr 1
      dsimp [b]
      field_simp
    have hpositive : 0 < Real.sqrt (2 * Real.pi) := by positivity
    rw [hsqrt]
    calc
      K * (Real.sqrt (2 * Real.pi) / Real.sqrt (1 + a)) =
          Real.exp (a / 2) / Real.sqrt (1 + a) := by
        dsimp [K]
        field_simp [hpositive.ne', (Real.sqrt_pos.2 ha).ne']
      _ = Real.exp ((1 / 2) * (a - Real.log (1 + a))) := by
        rw [show (1 / 2 : ℝ) * (a - Real.log (1 + a)) =
          a / 2 - Real.log (Real.sqrt (1 + a)) by rw [Real.log_sqrt ha.le]; ring,
          Real.exp_sub, Real.exp_log (Real.sqrt_pos.2 ha)]

end RieszChaos.ProofsB
