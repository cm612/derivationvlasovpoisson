module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# An elementary exponential inequality

Realises the Laplace trick `e^x ≤ 1 + x + 2x²` for `|x| ≤ 1` (rev4 R4.4.17b; node A.I6.11), by
`e^x ≤ 1 + x + (e-2) x²` on `x ≤ 1` and `e - 2 < 1 < 2`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `e^x ≤ 1 + x + 2 x²` for `|x| ≤ 1` (A.I6.11, R4.4.17b). -/
theorem exp_le_one_add_add_two_mul_sq (x : ℝ) (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  linarith [Real.abs_exp_sub_one_sub_id_le hx, sq_nonneg x, le_abs_self (Real.exp x - 1 - x)]

end CoulombCutoff
