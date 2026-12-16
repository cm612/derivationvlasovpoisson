module

public import CoulombCutoff.Infra.VP.SolutionOn
public import CoulombCutoff.Setting.Data

/-!
# Time reversal

Realises "using time reversal for `t < 0`" (rev4 L277--279; infrastructure I5; node A.I5.4, S4):
if `f` solves Vlasov--Poisson on `J` then `g(t, x, v) = f(-t, x, -v)` solves it on `-J`, and the
reflected datum of a short datum is again short (same `c, M, B`).
-/

@[expose] public section

namespace CoulombCutoff

/-- The time-reversed function `g(t, x, v) = f(-t, x, -v)` (A.I5.4). -/
def timeReverse (f : ℝ → Phase → ℝ) : ℝ → Phase → ℝ := fun t z => f (-t) (z.1, -z.2)

/-- Time reversal maps solutions on `J` to solutions on `-J` (A.I5.4). -/
theorem IsClassicalVPSolutionOn.timeReverse {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) :
    IsClassicalVPSolutionOn ω ((fun t : ℝ => -t) ⁻¹' J) (CoulombCutoff.timeReverse f) := by
  sorry

/-- The velocity-reflected datum of a short datum is a short datum with the same constants
(A.I5.4; the class is invariant under `v ↦ -v`). -/
theorem IsShortDatum.reflect {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    IsShortDatum c M B (fun z => fin (z.1, -z.2)) := by
  sorry

end CoulombCutoff
