module

public import CoulombCutoff.Long.S1Intro.Visits

/-!
# Consequences of Theorem 3 (rev3 §1.3)

Realises the sentences after Theorem 3 (rev3 L280-284; node B.1.16, R3.1.4, Q35, D18): "In particular
the number of particles entering a core up to time `T` is `O_D(N² ε²)`, hence `o(N)` when `β > 1/2`.
At `β = 67/120` the number of visiting pairs on a fixed short interval of positive length is of
order `N^{53/60}`. This counts encounters of the regularised system only."

Lean form (hypotheses of Theorem 1 as in `LongMainStatement`; `C_I` is `pairEncounterCount`, the
number of unordered pairs with `|X_i - X_j| ≤ ε` at some `t ∈ I`; a particle entering a core is in
such a pair, so the number of such particles is `≤ 2 C_{[0,T]}`):
* `fewEntries_of_visits`: `ℙ(C_{[0,T]} > C N² ε²) ≤ C N^{-D}`;
* `fewEntries_o_N` (D18: only for `β > 1/2`): for `δ > 0` the probability that `C_{[0,T]} > δ N`
  tends to `0`, for any sequence of cutoff kernels and flows (as in `EncounterCountLimit`);
* `visits_order_at_67_120`: at `β = 67/120` (`N² ε² = N^{53/60}`), for `0 ≤ a < b ≤ T` with `b - a`
  at most the `h₀` of Theorem 3 there are `c₁, c₂ > 0` such that
  `c₁ N^{53/60} ≤ C_{[a,b]} ≤ c₂ N^{53/60}` with probability `≥ 1 - C N^{-D}` (the constants `c₁, c₂`
  depend on `f` and `[a,b]` through `𝒜([a,b]) > 0`, the lower bound needs `𝒜 > 0` and `N^{-δ_β+ν} → 0`).
The last sentence ("counts encounters of the regularised system only") is a remark.

Differs from the paper: the interval of "fixed short length" is any `[a,b]` of length `≤ h₀`;
the constants of the order of magnitude depend on `f`.

Main declarations: `fewEntries_of_visits`, `fewEntries_o_N`, `visits_order_at_67_120`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- **Few particles enter a core** (rev3 L280-281, R3.1.4; B.1.16): `C_{[0,T]} = O_D(N² ε²)`. -/
theorem fewEntries_of_visits :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ D : ℝ, 0 < D →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 <
            (pairEncounterCount Φ (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  sorry

/-- **`o(N)` entries when `β > 1/2`** (rev3 L281-282, R3.1.4; B.1.16, D18). -/
theorem fewEntries_o_N :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Ioc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ Kε : ℕ → Pos → Pos, (∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale β N) C₀ (Kε N)) →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N, (∀ N : ℕ, 2 ≤ N → IsParticleFlow (Kε N) (Φ N)) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ => initialLaw fin N {Z₀ | δ * N <
            (pairEncounterCount (Φ N) (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)}) atTop (𝓝 0) := by
  sorry

/-- **Order of magnitude at `β = 67/120`** (rev3 L282-283, R3.1.4; B.1.16): on a short interval of
positive length the number of visiting pairs is of order `N² ε² = N^{53/60}`. -/
theorem visits_order_at_67_120 :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ c : ℝ, 0 < c → ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → b - a ≤ h₀ → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ D : ℝ, 0 < D → ∃ C : ℝ,
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale (67 / 120) N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ¬ (c₁ * (N : ℝ) ^ (53 / 60 : ℝ) ≤
              (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) ∧
            (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) ≤
              c₂ * (N : ℝ) ^ (53 / 60 : ℝ))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
