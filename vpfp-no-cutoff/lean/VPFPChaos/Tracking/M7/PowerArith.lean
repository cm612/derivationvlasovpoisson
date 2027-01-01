module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block L (m7): elementary real-power identities at exponent `1/3`

Used to simplify the parameters `ℓ = N^{-1/3}` in the tracking lower bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open Real

/-- The negative-one-third power cubes to the reciprocal. -/
lemma trkM7_rpow_neg_third_cube {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 3 : ℝ))) ^ 3 = x⁻¹ := by
  rw [← Real.rpow_natCast (x ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul hx.le]
  have h1 : (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 := by norm_num
  rw [h1, show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_one]

/-- The inverse of the negative-one-third power is the one-third power. -/
lemma trkM7_inv_rpow_neg_third {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 3 : ℝ)))⁻¹ = x ^ (1 / 3 : ℝ) := by
  rw [Real.rpow_neg hx.le (1 / 3 : ℝ), inv_inv]

/-- The two-thirds power factors into the value and its negative-one-third power. -/
lemma trkM7_rpow_two_thirds {x : ℝ} (hx : 0 < x) :
    x ^ (2 / 3 : ℝ) = x * x ^ (-(1 / 3 : ℝ)) := by
  have h := Real.rpow_add hx (1 : ℝ) (-(1 / 3 : ℝ))
  have h1 : (1 : ℝ) + (-(1 / 3 : ℝ)) = 2 / 3 := by norm_num
  rw [h1, Real.rpow_one] at h
  exact h

/-- The four-thirds power factors into the value and its one-third power. -/
lemma trkM7_rpow_four_thirds {x : ℝ} (hx : 0 < x) :
    x ^ (4 / 3 : ℝ) = x * x ^ (1 / 3 : ℝ) := by
  have h := Real.rpow_add hx (1 : ℝ) (1 / 3 : ℝ)
  have h1 : (1 : ℝ) + (1 / 3 : ℝ) = 4 / 3 := by norm_num
  rw [h1, Real.rpow_one] at h
  exact h

/-- The inverse square of the inverse-cube-root scale is the two-thirds power. -/
lemma trkM7_inv_ell_sq {x : ℝ} (hx : 0 < x) :
    ((x ^ (-(1 / 3 : ℝ))) ^ 2)⁻¹ = x ^ (2 / 3 : ℝ) := by
  rw [← inv_pow, trkM7_inv_rpow_neg_third hx]
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hx.le]
  norm_num

/-- The inverse-cube-root scale to power minus two is the two-thirds power. -/
lemma trkM7_ell_rpow_neg_two {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 3 : ℝ))) ^ (-2 : ℝ) = x ^ (2 / 3 : ℝ) := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (Real.rpow_nonneg hx.le _)]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact trkM7_inv_ell_sq hx

/-- The cube root is at least one when the argument is at least one. -/
lemma trkM7_one_le_rpow_third {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x ^ (1 / 3 : ℝ) :=
  Real.one_le_rpow hx (by norm_num)

/-- The negative-one-third power is at most one when the argument is at least one. -/
lemma trkM7_ell_le_one {x : ℝ} (hx : 1 ≤ x) : x ^ (-(1 / 3 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)

end VPFPChaos.Tracking.M7
