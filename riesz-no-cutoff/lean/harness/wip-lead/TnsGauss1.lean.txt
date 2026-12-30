module

public import RieszChaos.Soft.Coefficient
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
open MeasureTheory Set Real
namespace RieszChaos.ProofsB

lemma tns_gamma_three_half : Real.Gamma (3 / 2) = √π / 2 := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  rw [h]; ring

lemma tns_half_line_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-b * x ^ 2) = b ^ (-(3 / 2 : ℝ)) * (√π / 4) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := b)
    two_pos (by norm_num) hb
  simp only [Real.rpow_two] at h
  rw [h, show ((2:ℝ) + 1) / 2 = 3 / 2 by norm_num, tns_gamma_three_half,
    show -((2:ℝ) + 1) / 2 = -(3 / 2 : ℝ) by norm_num]
  ring

lemma tns_sq_line {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2) = b ^ (-(3 / 2 : ℝ)) * (√π / 2) := by
  have h := integral_comp_abs (f := fun t : ℝ => t ^ 2 * exp (-b * t ^ 2))
  simp only [sq_abs] at h
  rw [h, tns_half_line_sq hb]; ring

lemma tns_odd_line {b : ℝ} :
    ∫ x : ℝ, x * exp (-b * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * exp (-b * x ^ 2)) volume
  have h2 : ∫ x : ℝ, (fun x : ℝ => x * exp (-b * x ^ 2)) (-x)
      = -∫ x : ℝ, x * exp (-b * x ^ 2) := by
    rw [← integral_neg]; congr 1; funext x; simp only; rw [neg_sq]; ring
  linarith

lemma tns_gauss_line {b : ℝ} :
    ∫ x : ℝ, exp (-b * x ^ 2) = √(π / b) := integral_gaussian b

end RieszChaos.ProofsB
