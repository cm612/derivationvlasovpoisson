module

public import CoulombCutoff.Short.S2Log.Stopping
public import CoulombCutoff.Short.S2Log.ExceptionalTimes
public import CoulombCutoff.Short.S2Log.Velocities
public import CoulombCutoff.Short.S2Log.Mesh
public import CoulombCutoff.Short.S2Log.Centred
public import CoulombCutoff.Short.S1Intro.LogBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integration of `eq:centred` and one bootstrap step (Theorem 1, step 6)

Realises step 6 of the proof of rev4 Theorem 1 and R4.2.8 (node A.S2.13):
`|λ(t) - λ(s)| ≤ o(p) + 3 C B p (t - s)`, so that the stop is excluded for `t - s ≤ 1/(6C)`;
starting with `B = 1` and doubling `B` finitely many times gives `eq:log` on `[0,T]`.

Lean form: (i) `increment_bound_of_exceptional_times`: the real-analysis integration, for a
`C¹` function `g` (here `λ(·, Z₀)`) and a function `q` (here `P(·, Φ_· Z₀)`) with
`q t - q s = ∫_s^t Q̃` (`Q̃ = Q(·, Φ_· Z₀)`, interval integrable, `|Q̃| ≤ Lq`; F31) such that
`Q̃` is within `a` of `g'` outside an exceptional set of small measure; (ii) `bootstrap_step`, the
probabilistic one-step statement from `FixedTimeEstimate`: there is `τ₀ > 0` such that for every
`β ≥ 1` and `D > 0` the event `{λ(s) ≤ βp, ∃ t ∈ [s, s + τ₀], |λ(t) - λ(s)| > βp}` has
`initialLaw` measure `≤ C_D N^{-D}`, uniformly in the deterministic start time `s ∈ [0, T]`.
The assembly of the finitely many steps (Q4, Q6: bookkeeping of `A = 3B`, the number of
doublings `⌈T/τ₀⌉`) is `log_bound_of_fixed_time`.  Differs from the paper (Q6): the chaining of
exceptional events is made explicit there; here the step is for each `β` separately.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Integration along a trajectory (R4.2.8; A.S2.13): if `g' = g` is within `a` of `Q̃` off a
measurable set `E` of measure `≤ η`, `|g'| ≤ L`, `|Q̃| ≤ Lq` on `[s,t]`, `Q̃` is interval
integrable and `q t - q s = ∫_s^t Q̃`, then
`|(g t - g s) - (q t - q s)| ≤ a (t - s) + (L + Lq) η`. -/
theorem increment_bound_of_exceptional_times {g q g' Qt : ℝ → ℝ} {s t a L Lq η : ℝ} (hst : s ≤ t)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hLq : 0 ≤ Lq) (hη : 0 ≤ η)
    (hg : ∀ u ∈ Set.Icc s t, HasDerivAt g (g' u) u) (hgL : ∀ u ∈ Set.Icc s t, |g' u| ≤ L)
    (hQint : IntervalIntegrable Qt volume s t) (hq : q t - q s = ∫ r in s..t, Qt r)
    (hQL : ∀ u ∈ Set.Icc s t, |Qt u| ≤ Lq) {E : Set ℝ} (hE : MeasurableSet E)
    (hEη : volume E ≤ ENNReal.ofReal η)
    (hgood : ∀ u ∈ Set.Icc s t \ E, |g' u - Qt u| ≤ a) :
    |(g t - g s) - (q t - q s)| ≤ a * (t - s) + (L + Lq) * η := by
  sorry

/-- One bootstrap step (rev4 Theorem 1, step 6; A.S2.13): from `FixedTimeEstimate`, there is
`τ₀ > 0` such that for all `β ≥ 1`, `D > 0` there is `C_D` with, for every deterministic
`s ∈ [0,T]`,
`initialLaw {λ(s) ≤ β p, ∃ t ∈ [s, min(T, s + τ₀)], β p < |λ(t) - λ(s)|} ≤ C_D N^{-D}`. -/
theorem bootstrap_step (hfix : FixedTimeEstimate) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ β : ℝ, 1 ≤ β → ∀ D : ℝ, 0 < D → ∃ C_D : ℝ,
        ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
          IsClassicalVPSolution ω f → f 0 = fin →
          ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
            IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
            ∀ s ∈ Set.Icc (0 : ℝ) T,
              initialLaw fin N {Z₀ | logRatio Φ f fin s Z₀ ≤ β * pScale N ∧
                  ∃ t ∈ Set.Icc s (min T (s + τ₀)),
                    β * pScale N < |logRatio Φ f fin t Z₀ - logRatio Φ f fin s Z₀|} ≤
                ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
