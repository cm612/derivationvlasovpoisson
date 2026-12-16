module

public import CoulombCutoff.Short.S2Log.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The fixed-time estimate (Proposition 3, `prop:fixed`, `eq:fixed`)

Realises Proposition 3 of rev4 (R4.2.6; node A.S2.8) as the `Prop`-valued definition
`FixedTimeEstimate`, so that the deduction of Theorem 1 (`Assembly.lean`) takes it as an
argument; §4 proves it as `fixed_time_of_averaging` (A.S4.23; `S4Average/Assembly.lean`).

Differs from the paper (D7, Q3, Q4), reading of the quantifiers:
* `ψ` is an arbitrary family on `[-1, T+1]`, jointly continuous, `C¹_b` with sup bounds `Ψ`;
  the constants may depend on `Ψ` (and on `ω, T, c, M, B`), not on `A`, `N`, `f_in`, `f`;
  `𝓡 = Rcal ψ ω f N t Z` is built from `U^Q` with both centrings, `μ_t = f_t dz`;
* the classical solution bounds `eq:bounds` are derived (A.S2.1), not assumed;
* `P, Q` are sequences `N ↦ (ℝ → Config N → ℝ)`, possibly depending on `A, δ` (F31); the flow
  is unique so they do not depend on it; `Q` is the explicit derivative of `P` along the flow,
  and the identity `P(t) - P(s) = ∫ Q` along a.e. flow replaces "locally Lipschitz with derivative a.e.";
* "`o(p)`": for every `A ≥ 1` and `δ > 0` there is `N₀` such that for `N ≥ N₀`,
  `|P| ≤ δ p` off `G_t`; `N₀` (and `N₁`) depend only on `ω, T, c, M, B, Ψ` and `A, δ`, not on
  `fin, f, ψ`, `N`, `t`, `Φ` (REVIEW_FINDINGS F1);
* "outside a set of `μ_t^{⊗N}`-mass `≤ e^{-Ap}`": the set `FixedTimeBad` where `|P| ≤ δ p` or
  `|𝓡 - Q| ≤ C A p` fails lies in the slice at `t` of a measurable `G ⊆ ℝ × Config N` of
  `μ_t^{⊗N}`-mass `≤ e^{-Ap}`;
* "along paths with `max_i |V_i| ≤ N²` the derivative of `P` is bounded by a fixed power of
  `N`": `|Q| ≤ N^κ` at points of `[0,T] × {max |V_i| ≤ N²}`, for `N` large, `κ` fixed.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The hypothesis on `ψ` in Proposition 3 (R4.2.6): a jointly continuous family of vector
fields on phase space for `t ∈ [-1, T+1]`, each `C¹` with `‖ψ_t‖, ‖∇ψ_t‖ ≤ Ψ`. -/
structure IsBoundedC1Family (T Ψ : ℝ) (ψ : ℝ → Phase → Pos) : Prop where
  /-- Joint continuity in `(t, z)`. -/
  continuousOn : ContinuousOn (fun p : ℝ × Phase => ψ p.1 p.2)
    (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)
  /-- Each `ψ_t` is `C¹`. -/
  contDiff : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 1 (ψ t)
  /-- Sup bound on `ψ_t`. -/
  bound : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖ψ t z‖ ≤ Ψ
  /-- Sup bound on `∇ψ_t`. -/
  bound_fderiv : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖fderiv ℝ (ψ t) z‖ ≤ Ψ

/-- The exceptional set of `eq:fixed` at time `t` for parameters `A`, `δ` and constant `C`:
the configurations `Z` where `|P(t,Z)| ≤ δ p` or `|𝓡(t,Z) - Q(t,Z)| ≤ C A p` fails
(`p = N^{7/50}`; `Q` is the explicit "derivative of `P` along the flow"). -/
def FixedTimeBad (ψ : ℝ → Phase → Pos) (ω : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ}
    (P Q : ℝ → Config N → ℝ) (C A δ t : ℝ) : Set (Config N) :=
  {Z | δ * pScale N < |P t Z| ∨ C * A * pScale N < |Rcal ψ ω f N t Z - Q t Z|}

/-- **Proposition 3** (rev4 `prop:fixed`, `eq:fixed`, R4.2.6; A.S2.8), clause by clause.

For `ω ∈ {±1}`, `T > 0`, data constants `c, M, B` and a bound `Ψ`, there are `C, κ` and `N₁`,
and for all `A ≥ 1`, `δ > 0` an `N₀`, depending only on `ω, T, c, M, B, Ψ` (and `A, δ` for `N₀`),
such that for every short datum, classical solution `f` and bounded `C¹` family `ψ` there are
sequences of functions `P N`, `Q N` (which may depend on `A`, `δ`: weaker than the paper, enough
for the deduction, which uses one `A` per bootstrap step) with
1. `|Q N t Z| ≤ N^κ` for `N ≥ N₁`, `t ∈ [0,T]` and all `|V_i| ≤ N²`;
2. for `N ≥ N₁`, every particle flow `Φ` and a.e. initial configuration `Z₀`, for `0 ≤ s ≤ t ≤ T`,
   `r ↦ Q N r (Φ r Z₀)` is interval integrable and
   `P N t (Φ t Z₀) - P N s (Φ s Z₀) = ∫_s^t Q N r (Φ r Z₀) dr`. This integral identity
   replaces the paper's "locally Lipschitz `P` with derivative a.e.";
3. for `N ≥ N₀` there is a measurable `G ⊆ ℝ × Config N` such that for every `t ∈ [0,T]` the
   set `FixedTimeBad` is contained in the slice `G_t` and `μ_t^{⊗N}(G_t) ≤ e^{-A N^{7/50}}`.
The constant `C` is independent of `A`. `P, Q` are chosen after `fin, f, ψ` but `N₀, N₁` are not
(REVIEW_FINDINGS F1, F31: Theorem 1 needs them uniform over the data class). -/
def FixedTimeEstimate : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Ψ : ℝ, ∃ C κ : ℝ, ∃ N₁ : ℕ,
    ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ ψ : ℝ → Phase → Pos, IsBoundedC1Family T Ψ ψ →
      ∃ P Q : (N : ℕ) → ℝ → Config N → ℝ,
        (∀ N ≥ N₁, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) →
          |Q N t Z| ≤ (N : ℝ) ^ κ) ∧
        (∀ N ≥ N₁, ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
            ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
              IntervalIntegrable (fun r => Q N r (Φ r Z₀)) volume s t ∧
              P N t (Φ t Z₀) - P N s (Φ s Z₀) = ∫ r in s..t, Q N r (Φ r Z₀)) ∧
        ∀ N ≥ N₀, ∃ G : Set (ℝ × Config N), MeasurableSet G ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            FixedTimeBad ψ ω f (P N) (Q N) C A δ t ⊆ Prod.mk t ⁻¹' G ∧
            Measure.pi (fun _ : Fin N => vlasovMeasure f t) (Prod.mk t ⁻¹' G) ≤
              ENNReal.ofReal (Real.exp (-(A * pScale N)))

end CoulombCutoff
