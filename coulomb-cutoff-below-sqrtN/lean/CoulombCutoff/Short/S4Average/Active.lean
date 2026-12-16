module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S3Product.Parameter

/-!
# Active labels: `eq:active`

Realises `eq:active` (rev4 (4.8), L595-601; node A.S4.10; R4.4.10): with parameter `A`, if
`w_i > 0` then `∑_k |C_{ik}| ≲_A D₀ M` and `∑_j (|g^τ_{ij}| + |g^τ_{ji}|) ≲ D₀ τ M`
("use `H` within `m` and Bernstein beyond `m`"; "`eq:caps`, `eq:visit` with `r₀ ≥ ε`, sum over
shells").
Lean form: the predicate `AvgCtx.ActiveBounds c N t Z K` (both bounds with the same factor `K`) and
the theorem that it holds with `K = C_A (log N)^κ` outside an exceptional set of parameter `A`;
`C_A, κ, N₀` after `∀ A`.  `M = Mscale N = (Nε²)⁻¹`.
Differs from the paper: the first bound is also allowed a `log` power (harmless: `N^{-1/12}`
margins absorb it, see `averaging_exponent_inequalities`).

Main declarations: `AvgCtx.ActiveBounds`, `active_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The bounds of `eq:active` with constant `K`: for every label with `w_i > 0`,
`∑_k |C_{ik}| ≤ K D₀ M` and `∑_{j≠i} (|g^τ_{ij}| + |g^τ_{ji}|) ≤ K D₀ τ M` (A.S4.10). -/
def AvgCtx.ActiveBounds (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (K : ℝ) : Prop :=
  ∀ i, 0 < c.weight N t Z i →
    ∑ k, ‖Cik c.ω c.f t Z i k‖ ≤ K * D0Scale N * Mscale N ∧
    ∑ j ∈ Finset.univ.erase i, (‖c.gP N (tauScale N) t (Z i) (Z j)‖ +
        ‖c.gP N (tauScale N) t (Z j) (Z i)‖) ≤ K * D0Scale N * tauScale N * Mscale N

/-- **`eq:active`** (A.S4.10; R4.4.10). -/
theorem active_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ c.ActiveBounds N t Z (C_A * Real.log N ^ κ)} := by
  sorry

end CoulombCutoff
