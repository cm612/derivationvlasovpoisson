module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Scalar Taylor remainder for `(1/2)(x - log(1+x))` on `x ≥ c - 1` -/

set_option autoImplicit false

@[expose] public section

namespace RieszChaos.ProofsB

/-- For `c ∈ (0,1]` and `x ≥ c - 1`:
`|(1/2)(x - log(1+x)) - x²/4 + x³/6| ≤ (16(-log c) + 20) x⁴`. -/
lemma mas_log_remainder {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {x : ℝ} (hx : c - 1 ≤ x) :
    |(1 / 2 : ℝ) * (x - Real.log (1 + x)) - x ^ 2 / 4 + x ^ 3 / 6|
      ≤ (16 * (-Real.log c) + 20) * x ^ 4 := by
  have h1x : 0 < 1 + x := by linarith
  have hΛ : 0 ≤ -Real.log c := by
    have := Real.log_nonpos hc0.le hc1; linarith
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hab : |x| ^ 4 = x ^ 4 := by rw [pow_abs, abs_of_nonneg hx4]
  have key : (1 / 2 : ℝ) * (x - Real.log (1 + x)) - x ^ 2 / 4 + x ^ 3 / 6
      = -((Real.log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / 3) / 2) := by ring
  rw [key, abs_neg, abs_div, abs_two]
  suffices hg : |Real.log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / 3|
      ≤ (16 * (-Real.log c) + 20) * x ^ 4 by
    linarith [abs_nonneg (Real.log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / 3)]
  rcases le_total |x| (1 / 2) with hsmall | hbig
  · -- small case: Mathlib's remainder bound at n = 3 with y = -x
    have hy : |-x| < 1 := by rw [abs_neg]; linarith
    have hs := Real.abs_log_sub_add_sum_range_le hy 3
    have hsum : ∑ i ∈ Finset.range 3, (-x) ^ (i + 1) / ((i : ℝ) + 1)
        = -x + x ^ 2 / 2 - x ^ 3 / 3 := by
      simp [Finset.sum_range_succ]; ring
    rw [hsum, sub_neg_eq_add] at hs
    have hrw : Real.log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / 3
        = (-x + x ^ 2 / 2 - x ^ 3 / 3) + Real.log (1 + x) := by ring
    rw [hrw]
    have hden : 0 < 1 - |x| := by linarith
    have hbd : |-x| ^ (3 + 1) / (1 - |-x|) ≤ 2 * x ^ 4 := by
      rw [abs_neg, div_le_iff₀ hden]
      have h4 : |x| ^ (3 + 1) = x ^ 4 := by norm_num; exact hab
      rw [h4]
      nlinarith [mul_nonneg hx4 (by linarith [abs_nonneg x] : (0:ℝ) ≤ 2 * (1 - |x|) - 1)]
    have hC : 2 * x ^ 4 ≤ (16 * (-Real.log c) + 20) * x ^ 4 := by
      nlinarith [hx4, hΛ]
    linarith
  · -- large case: |x| ≥ 1/2
    have h3 : (1 / 8 : ℝ) ≤ |x| ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) hbig 3
      norm_num at this; linarith
    have hx4a : |x| / 8 ≤ x ^ 4 := by
      rw [← hab]; nlinarith [abs_nonneg x]
    have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) hbig 2
      rw [sq_abs] at this; norm_num at this; linarith
    have hsq : x ^ 2 ≤ 4 * x ^ 4 := by nlinarith
    have hcub : |x| ^ 3 ≤ 2 * x ^ 4 := by
      rw [← hab]; nlinarith [abs_nonneg x]
    have hL : |Real.log (1 + x)| ≤ (8 + 16 * (-Real.log c)) * x ^ 4 := by
      rcases le_total 0 x with hxp | hxn
      · have hLnn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
        have hLle : Real.log (1 + x) ≤ x := by
          have := Real.log_le_sub_one_of_pos h1x; linarith
        rw [abs_of_nonneg hLnn]
        have hxa : x = |x| := (abs_of_nonneg hxp).symm
        nlinarith [hx4a, mul_nonneg hΛ hx4]
      · have hLnp : Real.log (1 + x) ≤ 0 := Real.log_nonpos h1x.le (by linarith)
        have hLlo : Real.log c ≤ Real.log (1 + x) := Real.log_le_log hc0 (by linarith)
        rw [abs_of_nonpos hLnp]
        have hx4' : (1 / 16 : ℝ) ≤ x ^ 4 := by nlinarith
        nlinarith [mul_nonneg hΛ (sub_nonneg.2 hx4')]
    have b1 := abs_le.1 hL
    have b2 := neg_abs_le x
    have b3 := le_abs_self x
    have b4 := neg_abs_le (x ^ 3)
    have b5 := le_abs_self (x ^ 3)
    rw [abs_pow] at b4 b5
    have b6 : 0 ≤ x ^ 2 := sq_nonneg x
    rw [abs_le]
    constructor <;> nlinarith [b1.1, b1.2, b2, b3, b4, b5, hx4a, hsq, hcub, b6, mul_nonneg hΛ hx4]
end RieszChaos.ProofsB
