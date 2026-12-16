module

public import CoulombCutoff.Conventions
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.CutoffKernel
public import CoulombCutoff.Setting.ParticleSystem
public import CoulombCutoff.Setting.VlasovPoisson

/-!
# The logarithmic estimate of Theorem 1 (`eq:log`)

Realises `eq:log` of rev4 (1.4, R4.1.6), node A.S1.2, the first conclusion of Theorem 1
(`theo:main`): with probability `≥ 1 - C_D N^{-D}`, `sup_{0≤t≤T} |λ(t)| ≤ C N^{7/50}`.

Differs from the paper: D3 (the probability is the outer `initialLaw`-measure of the bad set
`badSet`), D4 (`f` is any `IsClassicalVPSolution` with `f 0 = f_in`), D6 (`N ≥ 2` instead of
"`N` large", constants enlarged), constants quantified as `∃ C, ∀ D, ∃ C_D` (S9).
The deduction from Proposition 3 is `log_bound_of_fixed_time` (S2Log/Assembly.lean); the
unconditional theorem is assembled later (S5).  The `Prop` lives here, upstream of §2, so that
the Theorem 1 statement layer does not import §2.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 `eq:log` (R4.1.6; A.S1.2): for either sign, `T > 0`, datum bounds `c, M, B`, there
is `C` such that for every `D > 0` there is `C_D` with
`initialLaw {Z₀ | ∃ t ∈ [0,T], C N^{7/50} < |λ(t)|} ≤ C_D N^{-D}`, for every short datum, every
classical solution with that datum, every `N ≥ 2` and every particle flow. -/
def LogBoundStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ, ∀ D : ℝ, 0 < D → ∃ C_D : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        initialLaw fin N (badSet Φ f fin T C) ≤ ENNReal.ofReal (C_D * (N : ℝ) ^ (-D))

end CoulombCutoff
