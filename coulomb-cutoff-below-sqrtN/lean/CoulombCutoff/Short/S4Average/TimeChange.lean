module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S3Product.Parameter

/-!
# Cost of changing the time: row sums

Realises the unlabelled display at rev4 L626-630 (node A.S4.13; R4.4.13): by Bernstein applied to
the absolute rows of `eq:caps`-`eq:rows`, for `l = m, τ`,
`max_i ∑_{j≠i} (l⁻¹|P^l_{ij}| + |B^l_{ij}|) ≲ τ + p/(N l ε) = o(1)` and
`max_i ∑_{j≠i} (|g^m_{ij}| + |g^m_{ji}|) ≲ m (τ + pM)`.
Consequently (assembly, `Assembly.lean`) changing times on pairs incident to omitted labels costs
`o(p)` in `eq:pairs`, and the short derivative terms of `eq:translation` cost `o(p)` by `eq:force`
since `m (pM)² = o(1)`.
Lean form: with parameter `A`, constants `C_A, κ` after `∀ A` (`≲` with logs and `A`-dependence);
the two displays are conjuncts of one exceptional set.
Differs from the paper: the "consequences" are not separate statements here; they enter the
assembly (A.S4.23).

Main declaration: `time_change_rows`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Row sums for the cost of changing the time** (A.S4.13; R4.4.13). -/
theorem time_change_rows :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ((∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ i,
            ∑ j ∈ Finset.univ.erase i,
              (|c.primP N l t (Z i) (Z j)| / l + |c.primB N l t (Z i) (Z j)|) ≤
            C_A * Real.log N ^ κ * (tauScale N + pScale N / (N * l * shortCutoff N))) ∧
          (∀ i, ∑ j ∈ Finset.univ.erase i,
              (‖c.gP N (mScale N) t (Z i) (Z j)‖ + ‖c.gP N (mScale N) t (Z j) (Z i)‖) ≤
            C_A * Real.log N ^ κ * mScale N * (tauScale N + pScale N * Mscale N)))} := by
  sorry

end CoulombCutoff
