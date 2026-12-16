module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S3Product.Parameter

/-!
# Derivative of the weights

Realises rev4 L636-645 (node A.S4.14; R4.4.14): with parameter `A`, `max_i |v_i| ≲_A p` (exponential
moment), and
`|𝔇_N w_i| ≲ τ⁻¹ + τ p M/r₀ + p/m ≲ N^{0.474}` ("translation and integration by parts in `I` cost
`O(I/τ)`, differentiating in velocity costs `C τ log²N/r₀` times `I`, the spatial term in `H` has
logarithmic gradient `≤ C/m`; by `eq:force`").
Lean form: along any particle flow `Φ` of `K_ε`, outside a set of parameter `A`, every `w_i` has a
derivative along the flow (`HasDNDerivAt`) bounded by `C_A (log N)^κ (τ⁻¹ + τ p M/r₀ + p/m)`;
the comparison `τ⁻¹ + τ p M/r₀ + p/m ≲ N^{0.474}` is `averaging_exponent_inequalities`
(A.S4.24).  `𝔇_N w_i = 0` where `w_i ∈ {0,1}` is a separate deterministic statement
(`DN_weight_eq_zero`), used in A.S4.23.
Differs from the paper: existence of the derivative is asserted (the paper's "understood almost
everywhere" is not needed for `w_i`, which is `C¹` in `Z` since `E ∈ C²_b`).

Main declarations: `DN_weight_le`, `DN_weight_eq_zero`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Derivative of the weights** (A.S4.14; R4.4.14). -/
theorem DN_weight_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ((∀ i, ‖(Z i).2‖ ≤ C_A * pScale N) ∧
          ∀ i, ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
            |d| ≤ C_A * Real.log N ^ κ *
              ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
                pScale N / mScale N))} := by
  sorry

/-- `𝔇_N w_i = 0` where `w_i ∈ {0, 1}` (`χ' = 0` on `(-∞,1] ∪ [2,∞)`; A.S4.14, A.S4.23). -/
theorem DN_weight_eq_zero :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, ∀ i, (c.weight N t Z i = 0 ∨ c.weight N t Z i = 1) →
      HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z 0 := by
  sorry

end CoulombCutoff
