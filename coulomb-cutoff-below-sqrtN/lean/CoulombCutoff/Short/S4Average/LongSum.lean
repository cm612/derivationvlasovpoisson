module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S3Product.Parameter

/-!
# Cancellation in each row: the long sum

Realises rev4 L646-657 (node A.S4.15; R4.4.15): for `w_i > 0` split the force smoothly at
`b = N^{-0.36}` and centre both parts; below `b` use `eq:caps`, `eq:visit`, above `b` use
Bernstein for the centred row, then remove `O(p)` summands of size `O(1/(Nb))` up to logarithms.
Thus for both times
`|∑_{j≠i} w_j P^l_{ij}| ≲ D₀ (1/(Nε) + b/(N r₀²)) + τ b + √(pτ/N) + p/(N b) ≲ N^{-0.485}`.
Lean form: with parameter `A`, for every `i` with `w_i > 0` and `l ∈ {m, τ}`,
`|∑_{j≠i} w_j P^l_{ij}| ≤ C_A (log N)^κ N^{-485/1000}`; the intermediate expression is
bounded termwise by `averaging_exponent_inequalities`.
Differs from the paper: the bound is stated at its final exponent; the product with
`|𝔇_N w_i| ≲ N^{0.474}` tending to zero is `averaging_exponent_inequalities`.

Main declaration: `long_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Row cancellation `≲ N^{-0.485}`** (A.S4.15; R4.4.15). -/
theorem long_sum_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ∀ i, 0 < c.weight N t Z i → ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
          |∑ j ∈ Finset.univ.erase i,
              c.weight N t Z j * c.primP N l t (Z i) (Z j)| ≤
            C_A * Real.log N ^ κ * (N : ℝ) ^ (-(485 / 1000 : ℝ))} := by
  sorry

end CoulombCutoff
