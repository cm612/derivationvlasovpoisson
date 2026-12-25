module

public import ChaosF.Section7.Proofs.TclStar

/-! # Job S2 (combinatorial part): dyadic classes for the changing factors `Chg Λ i k`.

`mlt_dyadic_cover`: a real `x ∈ [base, X]` lies in a dyadic band `[base 2^a, 2 base 2^a)` with
`a` in a range of size `log₂(2X/base) + 2`, so the classes `(y, u)` of `Chg` form `O(log² N)` pairs.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- Dyadic covering of an interval `[base, X]` by bands `[base 2^a, 2 base 2^a)`, `a` in a range. -/
theorem mlt_dyadic_cover (base x X : ℝ) (hb : 0 < base) (hx : base ≤ x) (hX : x ≤ X) :
    ∃ a ∈ Finset.range (⌈Real.logb 2 (2 * X / base)⌉₊ + 1),
      x ≤ base * 2 ^ a ∧ base * 2 ^ a < 2 * x := by
  have hq1 : 1 ≤ x / base := by rw [le_div_iff₀ hb]; linarith
  have hqpos : 0 < x / base := by linarith
  set t := Real.logb 2 (x / base) with ht
  have ht0 : 0 ≤ t := Real.logb_nonneg (by norm_num) hq1
  have hpt : (2 : ℝ) ^ t = x / base := Real.rpow_logb (by norm_num) (by norm_num) hqpos
  set a := ⌈t⌉₊ with ha
  have hta : t ≤ a := Nat.le_ceil t
  have hat : (a : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have hlo : x / base ≤ (2 : ℝ) ^ a := by
    rw [← hpt, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hta
  have hhi : (2 : ℝ) ^ a < 2 * (x / base) := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (a : ℝ) < 2 ^ (t + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hat
      _ = 2 * (x / base) := by rw [Real.rpow_add (by norm_num), Real.rpow_one, hpt]; ring
  have hXq : (2 : ℝ) ^ a ≤ 2 * X / base := by
    have : 2 * (x / base) ≤ 2 * X / base := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hX hb.le) (by norm_num)
    linarith
  have hXpos : 0 < X := lt_of_lt_of_le (by linarith) hX
  have h2Xb : 0 < 2 * X / base := div_pos (mul_pos two_pos hXpos) hb
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [Finset.mem_range]
    have hlog : (a : ℝ) ≤ Real.logb 2 (2 * X / base) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) h2Xb, Real.rpow_natCast]
      exact hXq
    have hle : (a : ℝ) ≤ (⌈Real.logb 2 (2 * X / base)⌉₊ : ℝ) := hlog.trans (Nat.le_ceil _)
    have : a ≤ ⌈Real.logb 2 (2 * X / base)⌉₊ := by exact_mod_cast hle
    omega
  · have h := (div_le_iff₀ hb).1 hlo
    linarith [mul_comm base ((2 : ℝ) ^ a)]
  · have h2 : (2 : ℝ) ^ a * base < 2 * (x / base) * base := mul_lt_mul_of_pos_right hhi hb
    have h3 : 2 * (x / base) * base = 2 * x := by field_simp
    linarith [mul_comm base ((2 : ℝ) ^ a)]

end ChaosF.Proofs
