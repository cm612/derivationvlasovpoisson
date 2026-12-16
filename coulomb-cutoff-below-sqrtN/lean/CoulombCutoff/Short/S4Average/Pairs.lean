module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S3Product.Parameter
public import CoulombCutoff.Infra.Probability.GLZ
public import CoulombCutoff.Infra.Probability.MomentTail
public import CoulombCutoff.Infra.Potential.Schur

/-!
# Sums over pairs: `eq:pairs`

Realises `eq:pairs` (rev4 (4.5), L560-574; node A.S4.6; R4.4.6, Q9): apply `eq:glz` (A.I6.4) to
`N P^τ/τ`, `N B^τ`, `U^{K_ε-K^τ}` (squared row norms `≲ 1/τ`, suprema `≲ 1/(τε)`, operator norms
`≲ τ`, `≲ τ`, `O(1)` by Schur's test); since `pτ → ∞` and `p/(Nτε) → 0`, with parameter `A`,
`|∑_{i<j} P^τ_{ij}| + |∑_{i<j} B^τ_{ij}| = o(p)` and `N⁻¹ |∑_{i<j} U^{K_ε-K^τ}_{ij}| ≲ A p`.
Lean form: `pairwiseSum`; the sums are `μ_t^{⊗N}`-random for `t ∈ [0,T]`; `o(p)` is
`∀ δ > 0 ∃ N₀` (`N₀` depends on `A, δ`); `≲ A p` is an explicit constant `C₆` independent of `A`
("only the last operator bound contributes to the constant in `Ap`").  `U^{K_ε-K^τ}` is
`UQ μ_t ψ_t (K_ε - K^τ)`.
Differs from the paper: none; symmetry of the kernels (Q9) is a consequence of `Q` odd.

Main declaration: `pairs_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:pairs`** (A.S4.6; R4.4.6; Q9). -/
theorem pairs_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₆ : ℝ, ∀ A : ℝ, 1 ≤ A →
      (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ParamExceptional A N (vlasovMeasure c.f t)
            {Z | C₆ * A * pScale N <
              (N : ℝ)⁻¹ * |pairwiseSum (UQ (vlasovMeasure c.f t) (c.ψ t)
                (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x)) Z|}) ∧
      ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ParamExceptional A N (vlasovMeasure c.f t)
            {Z | δ * pScale N <
              |pairwiseSum (c.primP N (tauScale N) t) Z| + |pairwiseSum (c.primB N (tauScale N) t) Z|} := by
  sorry

end CoulombCutoff
