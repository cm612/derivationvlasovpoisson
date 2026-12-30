module

public import RieszChaos.Infra.Concentration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set ProbabilityTheory Real RieszChaos.Concentration
open scoped NNReal

namespace RieszChaos.ProofsB

lemma rvs_pdf_shift (a x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)
      = gaussianPDFReal 0 1 (x + Real.sqrt 2 * a) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  linear_combination (a ^ 2 / 2) * h2

lemma rvs_bracket (a x : ℝ) (ha : 0 ≤ a) :
    gaussianPDFReal 0 1 x * max (1 - Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) 0
      = indicator (Ioi (-(a / Real.sqrt 2)))
          (fun y => gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 (y + Real.sqrt 2 * a)) x := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hinv : a / Real.sqrt 2 = a * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hpos.ne' two_ne_zero]
    linear_combination (-a) * hs2
  have hdc : Real.sqrt 2 * a * (-(a / Real.sqrt 2)) = -(a ^ 2) := by
    rw [hinv]
    linear_combination (-(a ^ 2 / 2)) * hs2
  have hd0 : 0 ≤ Real.sqrt 2 * a := mul_nonneg hpos.le ha
  by_cases hx : -(a / Real.sqrt 2) < x
  · rw [indicator_of_mem (mem_Ioi.2 hx), ← rvs_pdf_shift a x]
    have h1 : Real.sqrt 2 * a * (-(a / Real.sqrt 2)) ≤ Real.sqrt 2 * a * x :=
      mul_le_mul_of_nonneg_left hx.le hd0
    have ht : -a ^ 2 - Real.sqrt 2 * a * x ≤ 0 := by nlinarith
    have hexp : Real.exp (-a ^ 2 - Real.sqrt 2 * a * x) ≤ 1 := Real.exp_le_one_iff.2 ht
    rw [max_eq_left (by linarith)]
    ring
  · rw [indicator_of_notMem (fun h => hx (mem_Ioi.1 h))]
    have hle : x ≤ -(a / Real.sqrt 2) := not_lt.1 hx
    have h1 : Real.sqrt 2 * a * x ≤ Real.sqrt 2 * a * (-(a / Real.sqrt 2)) :=
      mul_le_mul_of_nonneg_left hle hd0
    have ht : 0 ≤ -a ^ 2 - Real.sqrt 2 * a * x := by nlinarith
    have hexp : 1 ≤ Real.exp (-a ^ 2 - Real.sqrt 2 * a * x) := Real.one_le_exp ht
    rw [max_eq_right (by linarith), mul_zero]

/-- G6 `rvs_normal_value`: `∫ (1 − exp(−a² − √2 a x))₊ dN(0,1)(x) = 2Φ(a/√2) − 1` for `a ≥ 0`. -/
theorem rvs_normal_value (a : ℝ) (ha : 0 ≤ a) :
    ∫ x, max (1 - Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) 0 ∂(gaussianReal 0 1)
      = 2 * standardNormalCDF (a / Real.sqrt 2) - 1 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hinv : a / Real.sqrt 2 = a * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hpos.ne' two_ne_zero]
    linear_combination (-a) * hs2
  have hd : Real.sqrt 2 * a = 2 * (a / Real.sqrt 2) := by
    rw [hinv]
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun x => gaussianPDFReal 0 1 x • max (1 - Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) 0)
      = indicator (Ioi (-(a / Real.sqrt 2)))
          (fun y => gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 (y + Real.sqrt 2 * a)) := by
    funext x
    rw [smul_eq_mul, rvs_bracket a x ha]
  rw [hfun, integral_indicator measurableSet_Ioi]
  have hint1 : Integrable (fun y => gaussianPDFReal 0 1 y) := integrable_gaussianPDFReal 0 1
  have hint2 : Integrable (fun y => gaussianPDFReal 0 1 (y + Real.sqrt 2 * a)) :=
    hint1.comp_add_right _
  rw [integral_sub hint1.integrableOn hint2.integrableOn]
  -- Φ(c) as a Lebesgue integral
  have hΦ : standardNormalCDF (a / Real.sqrt 2) = ∫ x in Iic (a / Real.sqrt 2),
      gaussianPDFReal 0 1 x := by
    rw [standardNormalCDF_eq_real_Iic, measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
        fun x _ => gaussianPDFReal_nonneg _ _ _)]
  -- total mass split at c
  have hmass : (∫ x in Iic (a / Real.sqrt 2), gaussianPDFReal 0 1 x)
      + (∫ x in Ioi (a / Real.sqrt 2), gaussianPDFReal 0 1 x) = 1 := by
    have h := integral_add_compl (μ := volume) (f := fun x => gaussianPDFReal 0 1 x)
      (s := Iic (a / Real.sqrt 2)) measurableSet_Iic hint1
    rw [compl_Iic, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
    exact h
  -- reflection: ∫_{Ioi(-c)} p = ∫_{Iic c} p
  have hA : ∫ x in Ioi (-(a / Real.sqrt 2)), gaussianPDFReal 0 1 x
      = standardNormalCDF (a / Real.sqrt 2) := by
    rw [hΦ, ← integral_comp_neg_Iic]
    congr 1
    funext x
    simp [gaussianPDFReal]
  -- translation: ∫_{Ioi(-c)} p(x + d) = ∫_{Ioi c} p
  have hB : ∫ x in Ioi (-(a / Real.sqrt 2)), gaussianPDFReal 0 1 (x + Real.sqrt 2 * a)
      = ∫ x in Ioi (a / Real.sqrt 2), gaussianPDFReal 0 1 x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have key : indicator (Ioi (-(a / Real.sqrt 2)))
        (fun x => gaussianPDFReal 0 1 (x + Real.sqrt 2 * a))
        = fun x => indicator (Ioi (a / Real.sqrt 2)) (fun y => gaussianPDFReal 0 1 y)
            (x + Real.sqrt 2 * a) := by
      funext x
      by_cases hx : -(a / Real.sqrt 2) < x
      · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem]
        rw [mem_Ioi, hd]
        linarith
      · rw [indicator_of_notMem (fun h => hx (mem_Ioi.1 h)), indicator_of_notMem]
        rw [mem_Ioi, hd]
        linarith
    rw [key]
    exact integral_add_right_eq_self (fun y => indicator (Ioi (a / Real.sqrt 2))
      (fun y => gaussianPDFReal 0 1 y) y) (Real.sqrt 2 * a)
  rw [hA, hB]
  linarith [hmass, hΦ]

end RieszChaos.ProofsB
