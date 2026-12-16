module

public import CoulombCutoff.Infra.VP.GlobalExistence
public import CoulombCutoff.Infra.VP.TimeReversal

/-!
# Non-vacuity of the main theorem

Realises "for global existence ... see Grass [Thm 4.2.1], using time reversal for `t < 0`"
(rev4 L277--279; infrastructure I5; node A.I5.5): every short datum has a classical solution on all
of `ℝ` (deviation D1 of PLAN S4), for both signs `ω = ±1`. Assembly: forward solution on `(-δ, ∞)`
(A.I5.3), reversed solution of the reflected datum on `(-∞, δ)` (A.I5.4), glued by uniqueness
(`vp_solution_unique_on`, `exists_vpSolution_on_union`).
-/

@[expose] public section

namespace CoulombCutoff

/-- Non-vacuity (A.I5.5): every short datum is the time-zero value of a classical solution on `ℝ`
for `ω = 1` and for `ω = -1`. -/
theorem exists_vpSolution_of_isShortDatum {ω : ℝ} (hω : ω = 1 ∨ ω = -1) :
    ∀ (c M B : ℝ) (fin : Phase → ℝ), IsShortDatum c M B fin →
      ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f ∧ f 0 = fin := by
  sorry

end CoulombCutoff
