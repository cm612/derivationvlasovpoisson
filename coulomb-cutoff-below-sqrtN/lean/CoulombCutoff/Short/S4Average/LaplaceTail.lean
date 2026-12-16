module

public import CoulombCutoff.Short.S4Average.TwoPartners
public import CoulombCutoff.Infra.Probability.Laplace

/-!
# Two partners: the Laplace trick and the tail

Realises rev4 L713-728 (node A.S4.20; R4.4.17b; Q11, Q16): "for the actual choice of `𝒢`,
`|X_j| ≲ D₀² τ M² = N^{-1/12}` for `j ∈ J ∩ 𝒢`.  This bound holds only on the samples under
consideration.  In order to preserve centring use `e^x ≤ 1 + x + 2x²` (`|x| ≤ 1`) (A.I6.11) and
`1 + x + 2x² > 0`.  Take `x = ± N^{0.002} X_j`.  On the event of the pointwise bounds majorise the
exponential of the sum by the product of the polynomials and integrate the latter over all `J`
variables.  The conditional integral is at most `exp(C_A N^{0.139} log^C N)`.  Hence the probability
of exceeding `p N^{-0.001}` in absolute value together with the stated bounds is at most
`2 exp(-c N^{0.141})`.  This absorbs the `exp(O(p log N))` possible choices of `𝒢`."
Lean form: for a *prescribed* colouring `ξ` and *prescribed* `𝒢` with `|𝒢ᶜ| ≤ K₁ p`, the
`μ_t^{⊗N}`-measure of the event
`{ |∑_{j∈J∩𝒢} X_j| > p N^{-0.001}, ∑_{i∈I}|a_i|² ≤ K₂/ε, ∀ i ∈ I∩𝒢: ∑_{i'∈I∩𝒢} Γ ≤ K₃ (log N)^κ D₀τ³M,
∀ j ∈ J∩𝒢: |X_j| ≤ K₄ (log N)^κ D₀²τM² }` is `≤ 2 exp(-c₀ N^{0.141})`, `c₀ > 0` and `N₀` depending on
`K₁,…,K₄, κ`, never on `ξ`, `𝒢`, `f`.  The union over the `≤ exp(O(p log N))` sets `𝒢` is taken in
`Colouring.lean`.
Differs from the paper: the three conditional bounds are explicit conjuncts of the event rather
than "samples under consideration"; the exponent `0.141` is `141/1000`.

Main declaration: `two_partner_tail`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Tail of the colour sum for a prescribed `𝒢`** (A.S4.20; R4.4.17b; Q11, Q16). -/
theorem two_partner_tail :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ K₁ K₂ K₃ K₄ κ : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ (ξ : Fin N → Bool) (𝒢 : Finset (Fin N)), ((𝒢ᶜ.card : ℕ) : ℝ) ≤ K₁ * pScale N →
      Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)
        {Z | (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N < |c.colourSum N t Z ξ 𝒢| ∧
          (∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
            K₂ * (shortCutoff N)⁻¹) ∧
          (∀ i ∈ colourClass ξ false ∩ 𝒢, ∑ i' ∈ colourClass ξ false ∩ 𝒢,
            c.Gamma N t (Z i) (Z i') ≤
              K₃ * Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N) ∧
          (∀ j ∈ colourClass ξ true ∩ 𝒢,
            |c.Xfun N t Z (colourClass ξ false) 𝒢 (Z j)| ≤
              K₄ * Real.log N ^ κ * D0Scale N ^ 2 * tauScale N * Mscale N ^ 2)} ≤
        ENNReal.ofReal (2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ)))) := by
  sorry

end CoulombCutoff
