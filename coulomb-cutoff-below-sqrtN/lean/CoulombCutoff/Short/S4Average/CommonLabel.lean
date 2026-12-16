module

public import CoulombCutoff.Short.S4Average.TwoTime
public import CoulombCutoff.Short.S4Average.Restrict
public import CoulombCutoff.Infra.Probability.Undecouple
public import CoulombCutoff.Short.S3Product.Disjoint

/-!
# One partner: `j = k` in `eq:last`

Realises rev4 L667-690 (node A.S4.17; R4.4.17a): "for `j = k` the unrestricted absolute sum has
expectation `≲ 1`.  Differentiating `eq:primitive` costs `k_2(s) + s k_3(s)` inside the integral, up
to `C/N`.  Thus the expectation is bounded, up to logarithms, by
`1 + ∫_0^τ (1/(ε+s) + s/(ε+s)²) ds ≲ 1`.  For the absolute sum on `𝒢` the contribution incident to
each label is `≲ D₀ τ M² = o(1)` by `eq:active`.  Applying `eq:disjoint` with `r = 2` gives `o(p)`
with parameter `A`."
Lean form: `common_label_expectation` is the expectation bound
`E ∑_{i≠j} |g^τ_{ij}| |C_{ij}| ≤ C (log N)^κ` (a lower integral in `ℝ≥0∞`);
`common_label_bound` is the conclusion: on the event `ActiveBounds K`, with `𝒢 = goodSet K` and
`K = C₀ (log N)^{κ₀}` (any polylogarithmic constant), `|∑_{i≠j∈𝒢} g_{ij} · C_{ij}| ≤ δ p` outside
a set of parameter `A`, for every `δ > 0` (`o(p)`), `N₀` depending on `A, δ, C₀, κ₀`.
Differs from the paper: `𝒢` is the explicit `goodSet` (a measurable function of `Z`, needed for
the weights `w_I` of `eq:disjoint`).

Main declarations: `common_label_expectation`, `common_label_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Expectation of the unrestricted absolute `j = k` sum is `≲ 1` (A.S4.17). -/
theorem common_label_expectation :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₇ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ Z, ENNReal.ofReal (∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖Cik c.ω c.f t Z i j‖)
        ∂(Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)) ≤
        ENNReal.ofReal (C₁₇ * Real.log N ^ κ) := by
  sorry

/-- **`j = k` terms of `eq:last` are `o(p)`** (A.S4.17; R4.4.17a). -/
theorem common_label_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ C₀ κ₀ : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | c.ActiveBounds N t Z (C₀ * Real.log N ^ κ₀) ∧
          δ * pScale N < |c.lastSumDiag N t Z (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)|} := by
  sorry

end CoulombCutoff
