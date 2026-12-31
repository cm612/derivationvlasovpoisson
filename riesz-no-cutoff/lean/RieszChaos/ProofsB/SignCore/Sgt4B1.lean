module

public import RieszChaos.Setting.Prelude
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The inverse integral on a shifted interval. -/
theorem sgt4b_int_inv (l R : ℝ) (hl : 0 < l) (hR : 0 ≤ R) :
    ∫ y in (0 : ℝ)..R, (l + y)⁻¹ = Real.log ((l + R) / l) := by
  have h : ∫ y in (0 : ℝ)..R, (l + y)⁻¹ = ∫ x in l..(l + R), x⁻¹ := by
    simpa using intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) l (a := 0) (b := R)
  rw [h, integral_inv_of_pos hl (by linarith)]

/-- The power integral on a shifted interval, for `0 < d`. -/
theorem sgt4b_int_pow (l R d : ℝ) (hl : 0 < l) (hR : 0 ≤ R) (hd : 0 < d) :
    ∫ y in (0 : ℝ)..R, (l + y) ^ (d - 1) ≤ (l + R) ^ d / d := by
  have h : ∫ y in (0 : ℝ)..R, (l + y) ^ (d - 1) = ∫ x in l..(l + R), x ^ (d - 1) := by
    simpa using intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ (d - 1)) l (a := 0) (b := R)
  rw [h, integral_rpow (Or.inl (by linarith))]
  have h1 : d - 1 + 1 = d := by ring
  rw [h1]
  apply div_le_div_of_nonneg_right _ hd.le
  have : 0 ≤ l ^ d := Real.rpow_nonneg hl.le d
  linarith

/-- Continuity of the kernel `1 + (l + |y|)^(-3+d)` on `Pos`. -/
theorem sgt4b_cont (l d : ℝ) (hl : 0 < l) :
    Continuous fun y : Pos => 1 + (l + ‖y‖) ^ (-3 + d) := by
  apply Continuous.add continuous_const
  apply Continuous.rpow (by fun_prop) continuous_const
  intro y
  left
  positivity

/-- Pointwise comparison of the radial integrand with the power integrand. -/
theorem sgt4b_radial_le (l R d : ℝ) (hl : 0 < l) (y : ℝ) (hy : 0 < y) :
    y ^ 2 * (Set.indicator (Iic R) (fun r : ℝ => 1 + (l + r) ^ (-3 + d)) y) ≤
      Set.indicator (Ioc 0 R) (fun r : ℝ => r ^ 2 + (l + r) ^ (d - 1)) y := by
  by_cases hyR : y ≤ R
  · have hI : y ∈ Iic R := hyR
    have hJ : y ∈ Ioc 0 R := ⟨hy, hyR⟩
    rw [Set.indicator_of_mem hI, Set.indicator_of_mem hJ]
    have hpos : 0 ≤ (l + y) ^ (-3 + d) := Real.rpow_nonneg (by linarith) _
    have hrel : (l + y) ^ (d - 1) = (l + y) ^ (2 : ℝ) * (l + y) ^ (-3 + d) := by
      rw [← Real.rpow_add (by linarith)]
      congr 1
      ring
    have hsq : y ^ 2 ≤ (l + y) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have key : y ^ 2 * (l + y) ^ (-3 + d) ≤ (l + y) ^ (d - 1) := by
      rw [hrel]
      exact mul_le_mul_of_nonneg_right hsq hpos
    nlinarith
  · have hI : y ∉ Iic R := hyR
    have hJ : y ∉ Ioc 0 R := fun h => hyR h.2
    rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hJ]
    simp

end RieszChaos.ProofsB
