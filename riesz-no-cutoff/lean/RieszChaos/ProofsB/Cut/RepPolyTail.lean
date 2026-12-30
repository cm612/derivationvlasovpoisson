module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- A polynomial fourth moment absorbs a sufficiently small exceptional
probability, without a pointwise bound on the multiplier. -/
theorem cut_repeat_poly_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {P : X → ℝ} {E : Set X} (hE : MeasurableSet E)
    (hP : MemLp (fun x => P x ^ 2) (ENNReal.ofReal 2) μ)
    {R C e c : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hmom : (∫ x, P x ^ 4 ∂μ) ≤ C * R ^ e)
    (htail : μ.real E ≤ R ^ (-(e + 2 * c))) :
    (∫ x in E, P x ^ 2 ∂μ) ≤ C ^ (1 / 2 : ℝ) * R ^ (-c) := by
  let g : X → ℝ := E.indicator (fun _ => 1)
  have hg : MemLp g (ENNReal.ofReal 2) μ :=
    memLp_indicator_const (ENNReal.ofReal 2) hE.nullMeasurableSet 1
      (Or.inr (measure_ne_top μ E))
  have hgn : ∀ᵐ x ∂μ, 0 ≤ g x :=
    ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => sq_nonneg (P x)) hgn hP hg
  have heq : (fun x => P x ^ 2 * g x) = E.indicator (fun x => P x ^ 2) := by
    funext x
    by_cases h : x ∈ E <;> simp [g, h]
  have hg₂ : (fun x => g x ^ 2) = E.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases h : x ∈ E <;> simp [g, h]
  have hP₂ : (fun x => (P x ^ 2) ^ 2) = fun x => P x ^ 4 := by
    funext x
    ring
  simp only [Real.rpow_two, heq, integral_indicator hE, hg₂, setIntegral_const, smul_eq_mul, mul_one, hP₂] at h
  refine h.trans ?_
  have hmono₀ := Real.rpow_le_rpow (integral_nonneg fun x => by positivity : 0 ≤ ∫ x, P x ^ 4 ∂μ)
    hmom (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hmono₁ := Real.rpow_le_rpow measureReal_nonneg htail (by norm_num : 0 ≤ (1 / 2 : ℝ))
  calc
    _ ≤ (C * R ^ e) ^ (1 / 2 : ℝ) * (R ^ (-(e + 2 * c))) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul hmono₀ hmono₁ (Real.rpow_nonneg measureReal_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hC (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
        ← Real.rpow_mul hR.le, mul_assoc, ← Real.rpow_add hR]
      congr 2
      ring

end RieszChaos.ProofsB
