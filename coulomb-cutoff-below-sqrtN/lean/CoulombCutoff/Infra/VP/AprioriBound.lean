module

public import CoulombCutoff.Infra.VP.SolutionOn
public import CoulombCutoff.Setting.Data

/-!
# A priori bound on the spatial density

Realises the a priori estimate behind global existence "with bounded spatial density" (rev4 L277--279,
citing Grass, Thm 4.2.1; infrastructure I5; node A.I5.1, E1). The paper's text is a citation; the
route (Pfaffelmoser--Schaeffer--Horst velocity bound for data with an exponential velocity
moment, or Lions--Perthame) is chosen in a later phase. Lean form: a bound on `‖ρ_t‖_∞` for
forward times `t ≤ T`, for classical solutions on any open time interval `J ∋ 0`, depending only on
`ω, T, c, M, B`. This is what makes the continuation argument (A.I5.3) work.
Differs from the paper: stated for solutions on an interval `J` (not necessarily global), as the
continuation needs it; named `vp_density_apriori_bound` rather than the PLAN's
`vp_velocity_support_bound` since the data are not compactly supported (no support bound).
Dependencies (not imported yet): A.I4.2 transport, A.I3.2 sup bound.
-/

@[expose] public section

namespace CoulombCutoff

/-- A priori bound `‖ρ_t‖_∞ ≤ C` for `0 ≤ t ≤ T`, `t ∈ J` (A.I5.1), for every classical solution on
an open interval `J ∋ 0` with `f 0 = f_in` a short datum, `C = C(ω, T, c, M, B)`. -/
theorem vp_density_apriori_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T)
    (c M B : ℝ) :
    ∃ C : ℝ, ∀ (J : Set ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolutionOn ω J f → (0 : ℝ) ∈ J → f 0 = fin →
      ∀ t ∈ J, 0 ≤ t → t ≤ T → ∀ x : Pos, |spatialDensity f t x| ≤ C := by
  sorry

end CoulombCutoff
