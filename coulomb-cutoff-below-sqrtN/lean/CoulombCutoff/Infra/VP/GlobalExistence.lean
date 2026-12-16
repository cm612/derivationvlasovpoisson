module

public import CoulombCutoff.Infra.VP.LocalExistence
public import CoulombCutoff.Infra.VP.AprioriBound

/-!
# Global existence forward in time

Realises global existence "with bounded spatial density" (rev4 L277--279, Grass, Thm 4.2.1;
infrastructure I5; node A.I5.3, E1) by continuation from local existence (A.I5.2) using the a priori
bound (A.I5.1). Lean form: a solution on `(-δ, ∞)` for some `δ > 0` with `f 0 = f_in`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Forward global existence (A.I5.3): for a short datum there are `δ > 0` and a classical
solution on `(-δ, ∞)` with `f 0 = f_in`. -/
theorem vp_global_existence_forward {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {c M B : ℝ}
    {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : ℝ → Phase → ℝ,
      IsClassicalVPSolutionOn ω (Set.Ioi (-δ)) f ∧ f 0 = fin := by
  sorry

end CoulombCutoff
