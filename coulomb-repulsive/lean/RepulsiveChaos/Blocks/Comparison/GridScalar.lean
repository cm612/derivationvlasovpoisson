module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit

/-- Closed-cell version of the floor estimate, including exact equality at
the distance threshold. The strict half-open floor bounds give the margin. -/
theorem lw_floor_close (x y d : ℝ) (hd : 0 < d) (h : |x-y| ≤ d) :
    |⌊x/d⌋ - ⌊y/d⌋| ≤ (1:ℤ) := by
  rw [abs_le] at h
  have hA := Int.floor_le (x / d)
  have hA' := Int.lt_floor_add_one (x / d)
  have hB := Int.floor_le (y / d)
  have hB' := Int.lt_floor_add_one (y / d)
  have eA : d * (x / d) = x := mul_div_cancel₀ _ hd.ne'
  have eB : d * (y / d) = y := mul_div_cancel₀ _ hd.ne'
  have mA := mul_le_mul_of_nonneg_left hA hd.le
  have mA' := mul_lt_mul_of_pos_left hA' hd
  have mB := mul_le_mul_of_nonneg_left hB hd.le
  have mB' := mul_lt_mul_of_pos_left hB' hd
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    have hz : ((⌊x / d⌋ : ℤ) : ℝ) + 2 ≤ ((⌊y / d⌋ : ℤ) : ℝ) := by
      exact_mod_cast (show ⌊x / d⌋ + 2 ≤ ⌊y / d⌋ by omega)
    have := mul_le_mul_of_nonneg_left hz hd.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have hz : ((⌊y / d⌋ : ℤ) : ℝ) + 2 ≤ ((⌊x / d⌋ : ℤ) : ℝ) := by
      exact_mod_cast (show ⌊y / d⌋ + 2 ≤ ⌊x / d⌋ by omega)
    have := mul_le_mul_of_nonneg_left hz hd.le
    nlinarith

end RepulsiveChaos.BlockTestSplit
