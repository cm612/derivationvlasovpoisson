module

public import CoulombCutoff.Short.S2Log.Defs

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
* `P` is a sequence `P N : ℝ → Config N → ℝ`, independent of `A`, locally Lipschitz in
  `(t, Z)` on `(-1, T+1) × (ℝ⁶)^N`; it does not depend on the flow (the flow is unique);
* "`o(p)`": for every `A ≥ 1` and `δ > 0` there is `N₀` such that for `N ≥ N₀`,
  `|P| ≤ δ p`; `N₀` (and `N₁`) depend only on `ω, T, c, M, B, Ψ` and `A, δ`, not on `fin, f, ψ`, `N`, `t`, `Φ`
  (REVIEW_FINDINGS F1);
* "outside a set of `μ_t^{⊗N}`-mass `≤ e^{-Ap}`": the set `FixedTimeBad` where the pair
  `|P| ≤ δ p`, "the derivative of `P` along the flow exists and `|𝓡 - 𝔇_N P| ≤ C A p`" fails
  has outer `μ_t^{⊗N}`-measure `≤ e^{-Ap}` (non-differentiability points are in the bad set);
* "along paths with `max_i |V_i| ≤ N²` the derivative of `P` is bounded by a fixed power of
  `N`": every existing derivative along the flow at a point of `[0,T] × {max |V_i| ≤ N²}` is
  at most `N^κ`, for `N` large, with `κ` fixed (depending only on `ω, T, c, M, B, Ψ`).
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
the configurations `Z` where it is *not* true that `|P(t,Z)| ≤ δ p` and the derivative of `P`
along the flow exists with `|𝓡(t,Z) - 𝔇_N P(t,Z)| ≤ C A p` (`p = N^{7/50}`). -/
def FixedTimeBad (ψ : ℝ → Phase → Pos) (ω : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ}
    (Φ : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ) (C A δ t : ℝ) : Set (Config N) :=
  {Z | ¬ (|P t Z| ≤ δ * pScale N ∧
      ∃ d : ℝ, HasDNDerivAt Φ P t Z d ∧ |Rcal ψ ω f N t Z - d| ≤ C * A * pScale N)}

/-- **Proposition 3** (rev4 `prop:fixed`, `eq:fixed`, R4.2.6; A.S2.8), clause by clause.

For `ω ∈ {±1}`, `T > 0`, data constants `c, M, B` and a bound `Ψ`, there are `C, κ` and `N₁`,
and for all `A ≥ 1`, `δ > 0` an `N₀`, depending only on `ω, T, c, M, B, Ψ` (and `A, δ` for `N₀`),
such that for every short datum, classical solution `f` and bounded `C¹` family `ψ` there is a
sequence of functions `P N` with
1. `P N` locally Lipschitz on `(-1, T+1) × Config N`;
2. for `N ≥ N₁`, along the particle flow at any point of `[0,T]` with all `|V_i| ≤ N²`, any
   derivative of `P N` along the flow is at most `N^κ` in absolute value;
3. for `N ≥ N₀`, every flow `Φ` and every `t ∈ [0,T]`, the set `FixedTimeBad` has
   `μ_t^{⊗N}`-(outer) measure at most `e^{-A N^{7/50}}`.
The constant `C` is independent of `A`. `P` is chosen after `fin, f, ψ` but `N₀, N₁` are not
(REVIEW_FINDINGS F1: Theorem 1 needs them uniform over the data class). -/
def FixedTimeEstimate : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Ψ : ℝ, ∃ C κ : ℝ, ∃ N₁ : ℕ,
    ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ ψ : ℝ → Phase → Pos, IsBoundedC1Family T Ψ ψ →
      ∃ P : (N : ℕ) → ℝ → Config N → ℝ,
        (∀ N : ℕ, LocallyLipschitzOn (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ)
          (fun q : ℝ × Config N => P N q.1 q.2)) ∧
        (∀ N ≥ N₁, ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) →
          ∀ d : ℝ, HasDNDerivAt Φ (P N) t Z d → |d| ≤ (N : ℝ) ^ κ) ∧
        ∀ N ≥ N₀,
          ∀ Φ : ℝ → Config N → Config N,
            IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              Measure.pi (fun _ : Fin N => vlasovMeasure f t)
                  (FixedTimeBad ψ ω f Φ (P N) C A δ t) ≤
                ENNReal.ofReal (Real.exp (-(A * pScale N)))

end CoulombCutoff
