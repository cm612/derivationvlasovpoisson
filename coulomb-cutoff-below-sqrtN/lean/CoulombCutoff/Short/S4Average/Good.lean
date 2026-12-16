module

public import CoulombCutoff.Short.S4Average.Active
public import CoulombCutoff.Short.S4Average.Gamma
public import CoulombCutoff.Short.S3Product.Omit

/-!
# The good set `𝒢`: `eq:good`

Realises `eq:good` (rev4 (4.9), L612-622; node A.S4.12; R4.4.12; Q8): applying Lemma 4 to `H` and
to `Γ` divided by its deterministic bound `C (log N)^C τ³ M`, and intersecting the retained sets,
gives `𝒢` omitting `O(p)` labels with `w_i = 1` and `∑_{i'∈𝒢} Γ(z_i, z_{i'}) ≲ D₀ τ³ M` for all
`i ∈ 𝒢`.
Lean form: `AvgCtx.goodSet c N t K Z` is the explicit intersection of the two retained sets
`omitGood` of `S3Product` (first-in-order choice, so no `choose`; the paper's "measurable choice"),
for the normalisation constant `K` of `Γ`; `AvgCtx.IsGoodFor c N t Z K 𝒢` is the list of
properties.  `goodSet_exists` gives `K = C (log N)^κ` with exceptional set of parameter `A`.
Differs from the paper: `goodSet_exists` holds for every `K = C₀ (log N)^{κ₀}` with `C₀ ≥ C₁₂`,
`κ₀ ≥ κ` (the consumers need `ActiveBounds` and `IsGoodFor` at the same `K`; F23'), `N ≥ 3`; Lemma 4 is applied twice and the omitted counts add (`O(p)` with
constant `2 C_{Lemma 4}`), rather than once to the pair; the set depends on `t` through `H`, `Γ`.

Main declarations: `AvgCtx.goodSet`, `AvgCtx.IsGoodFor`, `goodSet_exists`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The retained set: `omitGood H D₀ ∩ omitGood (Γ / (K τ³ M)) D₀` (A.S4.12). -/
noncomputable def AvgCtx.goodSet (c : AvgCtx) (N : ℕ) (t K : ℝ) (Z : Config N) : Finset (Fin N) :=
  omitGood (c.Hvisit N t) (D0Scale N) Z ∩
    omitGood (fun y y' => c.Gamma N t y y' / (K * tauScale N ^ 3 * Mscale N)) (D0Scale N) Z

/-- The properties of `eq:good` with constant `K`: at most `K p` omitted labels, and for
`i ∈ 𝒢` the weight is `1` and `∑_{i'∈𝒢} Γ(z_i, z_{i'}) ≤ K D₀ τ³ M` (A.S4.12). -/
def AvgCtx.IsGoodFor (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (K : ℝ) (𝒢 : Finset (Fin N)) :
    Prop :=
  ((𝒢ᶜ.card : ℕ) : ℝ) ≤ K * pScale N ∧
    ∀ i ∈ 𝒢, c.weight N t Z i = 1 ∧
      ∑ i' ∈ 𝒢, c.Gamma N t (Z i) (Z i') ≤ K * D0Scale N * tauScale N ^ 3 * Mscale N

/-- **`eq:good`** (A.S4.12; R4.4.12; Q8). -/
theorem goodSet_exists :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₂ κ : ℝ, ∀ C₀ : ℝ, C₁₂ ≤ C₀ → ∀ κ₀ : ℝ, κ ≤ κ₀ → ∀ A : ℝ, 1 ≤ A →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ c.IsGoodFor N t Z (C₀ * Real.log N ^ κ₀)
          (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)} := by
  sorry

end CoulombCutoff
