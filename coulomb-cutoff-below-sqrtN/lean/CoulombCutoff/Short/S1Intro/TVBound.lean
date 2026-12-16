module

public import CoulombCutoff.Short.S1Intro.LogBound
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# The marginal estimate of Theorem 1 (`eq:tv`)

Realises `eq:tv` of rev4 (1.5, R4.1.7), node A.S1.3, the second conclusion of Theorem 1:
for all `1 ≤ k ≤ N`, `sup_{0≤t≤T} ‖F_N^{(k)}(t) - f_t^{⊗k}‖_TV ≤ C √k N^{-43/100}`.

Differs from the paper: D2 (Mathlib `tvDist` is the full `L¹` mass `|μ - ν|(univ)`, the paper's "total variation" norm; the
same normalisation, the paper not defining `‖·‖_TV` separately), D5 (deterministic, with the same `C` as `eq:log` and independent of `D`),
D6 (`N ≥ 2`).  `F_N^{(k)}(t)` is `marginalLaw` (first `k` particles of the law of `Z(t)`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 `eq:tv` (R4.1.7; A.S1.3). -/
def TVBoundStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
          tvDist (marginalLaw Φ fin t k hk) (productLaw f t k) ≤
            C * Real.sqrt k * (N : ℝ) ^ (-(43 / 100 : ℝ))

end CoulombCutoff
