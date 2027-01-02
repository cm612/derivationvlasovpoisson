module

public import VPFPChaos.Tracking.H4.Close.FTimeBd

/-!
# H4 closing: the singular time integral of the A4 bound

`∫_0^t (√(ν(t-s)))⁻¹ ds = 2√t/√ν`, the integral of the pointwise bound
`U(s) ≤ C a^{-2}/√(ν(t-s))` of the velocity gradient.

Main declaration: `trkH4f_inv_sqrt_integral`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set
open scoped NNReal ENNReal

/-- `∫_0^t (t-s)^{-1/2} ds = 2√t`. -/
lemma trkH4f_rpow_half_integral {t : ℝ} :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2) : ℝ) = 2 * Real.sqrt t := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (a := (0 : ℝ)) (b := t) t
  simp only [sub_self, sub_zero] at h
  rw [h, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
    Real.sqrt_eq_rpow]
  norm_num
  ring

/-- The integral of `(√(ν(t-s)))⁻¹` over `[0,t]`. -/
lemma trkH4f_inv_sqrt_integral {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (Real.sqrt (ν * (t - s)))⁻¹ = 2 * Real.sqrt t / Real.sqrt ν := by
  have hpt : ∫ s in (0 : ℝ)..t, (Real.sqrt (ν * (t - s)))⁻¹ =
      ∫ s in (0 : ℝ)..t, (Real.sqrt ν)⁻¹ * (t - s) ^ (-(1 / 2) : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hts : 0 ≤ t - s := by linarith [hs.2]
    simp only
    rw [Real.sqrt_mul hν.le, mul_inv, Real.rpow_neg hts, Real.sqrt_eq_rpow (t - s),
      Real.sqrt_eq_rpow ν]
  rw [hpt, intervalIntegral.integral_const_mul, trkH4f_rpow_half_integral]
  ring

/-- `s ↦ (√(ν(t-s)))⁻¹` is interval integrable on `[0,t]`. -/
lemma trkH4f_inv_sqrt_intervalIntegrable {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => (Real.sqrt (ν * (t - s)))⁻¹) volume 0 t := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := h1.comp_sub_left t
  rw [sub_zero, sub_self] at h2
  have h3 : IntervalIntegrable (fun s : ℝ => (Real.sqrt ν)⁻¹ * (t - s) ^ (-(1 / 2) : ℝ))
      volume 0 t := by
    apply IntervalIntegrable.const_mul
    exact h2.symm
  apply h3.congr_ae
  rw [Set.uIoc_of_le ht]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun s hs => ?_
  have hts : 0 ≤ t - s := by linarith [hs.2]
  rw [Real.sqrt_mul hν.le, mul_inv, Real.rpow_neg hts, Real.sqrt_eq_rpow (t - s),
    Real.sqrt_eq_rpow ν]

end VPFPChaos.Tracking.H4.Close
