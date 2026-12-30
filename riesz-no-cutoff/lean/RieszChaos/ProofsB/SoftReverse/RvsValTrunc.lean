module

public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- For `A ≥ 1` the truncation `g_A` is at least `A` once `exp x > A`. -/
lemma rvsValTrunc_ge_of_gt {A x : ℝ} (hA : 1 ≤ A) (hx : A < Real.exp x) :
    A ≤ rvsTruncGA A x := by
  have hApos : 0 < A := by linarith
  have hlog : Real.log A < x := by
    rw [← Real.exp_lt_exp, Real.exp_log hApos]
    exact hx
  have h1 : rvsTruncGA A (Real.log A) = A := by
    have := rvsTruncGA_eq_exp hA (x := Real.log A) (by rw [Real.exp_log hApos])
    rw [this, Real.exp_log hApos]
  have hm := rvsTruncGA_monotone hA hlog.le
  rw [h1] at hm
  exact hm

/-- **Truncation is invisible.** For `A ≥ 1`, the integrand `(1 − g_A(x))₊` equals `(1 − eˣ)₊`
for every real `x`. -/
lemma rvsVal_trunc_max_eq {A : ℝ} (hA : 1 ≤ A) (x : ℝ) :
    max (1 - rvsTruncGA A x) 0 = max (1 - Real.exp x) 0 := by
  by_cases hx : Real.exp x ≤ A
  · rw [rvsTruncGA_eq_exp hA hx]
  · have hx' : A < Real.exp x := not_le.mp hx
    have h1 := rvsValTrunc_ge_of_gt hA hx'
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end RieszChaos.ProofsB
