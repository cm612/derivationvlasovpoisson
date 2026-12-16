module

public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Short.S2Log.FixedTime
public import CoulombCutoff.Short.S1Intro.LogBound
public import CoulombCutoff.Short.S3Product.Parameter

/-!
# Transfer of the estimates for independent points to positive times

Realises the sentence "The estimates for independent points can now be used at positive times by
`eq:log` and `eq:transfer`, taking `A` large" (rev4 L750-751, R4.5.4; node A.S5.1), the key
principle of rev4 §5.

Lean form: if an event `S ⊆ Config N` is exceptional with parameter `A` for the product law
`μ_t^{⊗N}` (mass `≤ e^{-A p}`, `p = N^{7/50}`), then the interacting configuration `Z(t)` lies in
`S` with probability at most `e^{-(A - C) p} + C_D N^{-D}`, where `C` is the constant of
`eq:log` and `C_D` the `D`-dependent constant of `eq:log`: split on `{λ(t) ≤ C p}`, apply
`transfer_bound` there (A.S2.7), and `eq:log` (A.S1.2) off it.
Differs from the paper (Q5, D10): the threshold `B` of `eq:transfer` is the explicit `C` of
`eq:log`; the statement is for one fixed deterministic time `t ∈ [0, T]` (the time-uniform
use in §5 is by integration in `t`, or by the stopping argument of §2); the transferred set is
an arbitrary subset (outer measure, D3).

Main declarations: `transfer_fixed_time_estimates`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Transfer at positive times** (rev4 R4.5.4, L750; A.S5.1). With `C` the constant of `eq:log`
(depending only on `ω, T, c, M, B`), for every `D > 0` there is `C_D` such that for every short
datum, classical solution `f` with `f 0 = f_in`, `N ≥ 2`, particle flow `Φ`, time `t ∈ [0,T]`,
`A ≥ 0` and `S ⊆ Config N` with `μ_t^{⊗N}(S) ≤ e^{-A p}`:
`P(Z(t) ∈ S) ≤ e^{-(A - C) p} + C_D N^{-D}`. -/
theorem transfer_fixed_time_estimates :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ, ∀ D : ℝ, 0 < D → ∃ C_D : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ A : ℝ, 0 ≤ A → ∀ S : Set (Config N),
            ParamExceptional A N (vlasovMeasure f t) S →
            initialLaw fin N {Z₀ | Φ t Z₀ ∈ S} ≤
              ENNReal.ofReal (Real.exp (-((A - C) * pScale N))) +
                ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
