module

public import CoulombCutoff.Setting.Data

/-!
# An explicit short datum

Auxiliary to the non-vacuity statement of Theorem 1 (A.I5.5, `ShortMainNonVacuity`, first clause):
the class `IsShortDatum c M B` of rev4 §1 is not empty. Not a paper item.

Planned witness: `f_in(x, v) = Z⁻¹ ∏_{k<3} sech(x_k) sech(v_k)`, with `Z` its integral. Then
`∇ log f_in = -(tanh x_k, tanh v_k)_k` and `∇² log f_in = -diag(sech² x_k, sech² v_k)` are bounded,
and `e^{c|v|} f_in` is integrable for `c < 1`, since `sech y ≤ 2 e^{-|y|}`.

Main declarations: `exists_isShortDatum`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Some short datum exists (A.I5.5, first clause of `ShortMainNonVacuity`). -/
theorem exists_isShortDatum : ∃ c M B : ℝ, ∃ fin : Phase → ℝ, IsShortDatum c M B fin := by
  sorry

end CoulombCutoff
