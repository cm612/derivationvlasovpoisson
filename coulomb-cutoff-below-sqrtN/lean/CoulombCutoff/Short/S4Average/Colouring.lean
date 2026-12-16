module

public import CoulombCutoff.Short.S4Average.LaplaceTail
public import CoulombCutoff.Short.S4Average.CommonLabel
public import CoulombCutoff.Short.S3Product.ForceAssembly
public import CoulombCutoff.Infra.Probability.FubiniMarkov
public import Mathlib.Probability.UniformOn

/-!
# Two partners: colouring, Fubini and Markov

Realises rev4 L730-737 (node A.S4.21; R4.4.17c; Q16, D11): "by Fubini and Markov, outside an
exception of probability at most `e^{-Ap}` the proportion of failing colourings is at most
`N^{-10}`, using an increased parameter in `eq:force`.  Their contribution to the average is
negligible by the deterministic bounds `eq:caps` and `|C_{ik}| ≲ M`.  The chosen `𝒢` is independent
of the colouring, and each distinct triple is kept with probability `1/8`."
Lean form: `colourLaw N` is the uniform law on `Fin N → Bool`; a colouring *fails* at `Z` if
`|∑_{j∈J∩𝒢} X_j| > p N^{-0.001}` or `∑_{i∈I}|a_i|² > K₂/ε`, where `𝒢 = goodSet K Z` and
`K = C₀ (log N)^{κ₀}`.  The statement: with parameter `A`, on the event `ActiveBounds K ∧
IsGoodFor K 𝒢`, the failing proportion is `≤ N^{-10}`; `K₂, N₀` depend on `A, C₀, κ₀` and the
data bounds.  It uses `two_partner_tail` (union over the `exp(O(p log N))` prescribed sets,
`|𝒢ᶜ| ≤ K p`), `force_sq_sum_le` (A.S3.6, for each colouring, with parameter `A' > A`, the colouring
being independent of the points) and `measure_exceptional_times_le`-type Fubini–Markov
(A.I6.12; there on `[0,T]`, here on the finite colour space: the same product-space argument).
Differs from the paper: the passage from "proportion of failing colourings small" to the triple
sum is in `Last.lean`.

Main declarations: `colourLaw`, `colouring_good`, `colourSum_expectation`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The uniform law of a random 2-colouring of the labels (rev4 L694; A.S4.21). -/
noncomputable def colourLaw (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N => ProbabilityTheory.uniformOn (Set.univ : Set Bool))

/-- **Most colourings are good** (A.S4.21; R4.4.17c; Q16, D11). -/
theorem colouring_good :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ C₀ κ₀ : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ K₂ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | c.ActiveBounds N t Z (C₀ * Real.log N ^ κ₀) ∧
          c.IsGoodFor N t Z (C₀ * Real.log N ^ κ₀) (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z) ∧
          ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) <
            colourLaw N {ξ | ¬ (|c.colourSum N t Z ξ (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)| ≤
                (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ∧
              ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
                K₂ * (shortCutoff N)⁻¹)}} := by
  sorry

/-- **Expectation of the colour sum** (REVIEW_FINDINGS F25'; A.S4.21: "each distinct triple is
kept with probability `1/8`"): for fixed `Z` and a fixed set `𝒢` (independent of the colouring),
`E_ξ ∑_{j∈J∩𝒢} X_j = (1/8) ∑_{i≠j∈𝒢} ∑_{k∉{i,j}} g^τ_{ij} · C_{ik}`.  The terms `k = i` vanish
since `C_{ii} = 0`, and `k = j` is excluded as `k ∈ I`, `j ∈ J`. -/
theorem colourSum_expectation (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (𝒢 : Finset (Fin N)) :
    ∫ ξ, c.colourSum N t Z ξ 𝒢 ∂(colourLaw N) = (1 / 8) * c.lastSumTriple N t Z 𝒢 := by
  sorry

end CoulombCutoff
