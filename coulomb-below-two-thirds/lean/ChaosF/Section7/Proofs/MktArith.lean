module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Job MKt, lemma F7: the arithmetic of one class

With `q = 1/N`, the class sum `N τ z' · f' · N h r² u min(1,u³) · q/(r u)` is at most `N τ z' f' · √(q h)`
as soon as `r ≤ d₊ = (N h)^{-1/2}`: the factor `N h q r` is `h r ≤ √(q h)`.
-/

@[expose] public section

namespace ChaosF.Proofs

/-- `h r ≤ √(q h)` for `r ≤ (N h)^{-1/2}` and `q = 1/N`. -/
theorem mkt_hr_le_sqrt (N q h r : ℝ) (hN : 0 < N) (hq : q = N⁻¹) (hh : 0 < h) (_hr : 0 ≤ r)
    (hrd : r ≤ (N * h) ^ (-(1 / 2 : ℝ))) :
    h * r ≤ Real.sqrt (q * h) := by
  have hx : 0 < N * h := mul_pos hN hh
  have hpow : (N * h) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (N * h))⁻¹ := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  have hsx : 0 < Real.sqrt (N * h) := Real.sqrt_pos.2 hx
  have hid : Real.sqrt (q * h) = h / Real.sqrt (N * h) := by
    have h1 : Real.sqrt (q * h) * Real.sqrt (N * h) = h := by
      rw [← Real.sqrt_mul (by rw [hq]; positivity)]
      have : q * h * (N * h) = h ^ 2 := by rw [hq]; field_simp
      rw [this, Real.sqrt_sq hh.le]
    rw [eq_div_iff hsx.ne']
    exact h1
  rw [hpow] at hrd
  rw [hid, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hrd hh.le

/-- **F7**: the class sum is bounded by `N τ z' f' √(q h)`. -/
theorem mkt_class_sum (N q h r u τ z' f' : ℝ) (hN : 0 < N) (hq : q = N⁻¹) (hh : 0 < h) (hr : 0 < r)
    (hrd : r ≤ (N * h) ^ (-(1 / 2 : ℝ))) (hu : 0 < u) (hτ : 0 ≤ τ) (hz : 0 ≤ z') (hf : 0 ≤ f') :
    (N * τ * z' * f') * (N * h * r ^ 2 * u * min 1 (u ^ 3)) * (q / (r * u)) ≤
      (N * τ * z' * f') * Real.sqrt (q * h) := by
  have hX : 0 ≤ N * τ * z' * f' := by positivity
  have hm0 : 0 ≤ min 1 (u ^ 3) := le_min zero_le_one (by positivity)
  have hm1 : min 1 (u ^ 3) ≤ 1 := min_le_left _ _
  have hid : (N * h * r ^ 2 * u * min 1 (u ^ 3)) * (q / (r * u)) =
      (h * r) * min 1 (u ^ 3) := by
    rw [hq]
    field_simp
  have hHR := mkt_hr_le_sqrt N q h r hN hq hh hr.le hrd
  calc (N * τ * z' * f') * (N * h * r ^ 2 * u * min 1 (u ^ 3)) * (q / (r * u))
      = (N * τ * z' * f') * ((h * r) * min 1 (u ^ 3)) := by rw [mul_assoc, hid]
    _ ≤ (N * τ * z' * f') * (Real.sqrt (q * h) * 1) := by
        apply mul_le_mul_of_nonneg_left _ hX
        exact mul_le_mul hHR hm1 hm0 (Real.sqrt_nonneg _)
    _ = (N * τ * z' * f') * Real.sqrt (q * h) := by rw [mul_one]

end ChaosF.Proofs
