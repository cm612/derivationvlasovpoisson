module

public import CoulombCutoff.Short.S4Average.Defs

/-!
# Row bounds: `eq:rows`

Realises `eq:rows` (rev4 (4.4), L548-558; node A.S4.5; R4.4.5): with `‖·‖_{row,q}` the row
`L^q(μ)` norm,
`N ‖ |P^l| + l|B^l| + |g^l| ‖_{row,1} ≲ l τ` and `N² ‖ |P^l| + l|B^l| ‖²_{row,2} ≲ l`.
Lean form: written out pointwise, `≲` being `C (log N)^κ` with `C, κ, N₀` depending only on the
data bounds; for `l ∈ {m, τ}` and `t ∈ [0,T]`.  "A row norm is taken in either variable uniformly in
the other" (rev4 L384): both the row (integrate `z'`, fixed `z`) and the column (integrate `z`,
fixed `z'`) are stated.  `g^l` is the gradient of the *centred* `P^l` (`AvgCtx.gP`).
Differs from the paper: row norms are expanded (no `‖·‖_{row,q}` for `q = 1, 2` of the kernels of
`Infra/Probability/Norms.lean`, which is for `L²` rows only).

Main declaration: `rows_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:rows`** (A.S4.5; R4.4.5). -/
theorem rows_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₅ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      (∀ z, (N : ℝ) * ∫ z', (|c.primP N l t z z'| + l * |c.primB N l t z z'| +
          ‖c.gP N l t z z'‖) ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * (l * tauScale N)) ∧
      (∀ z', (N : ℝ) * ∫ z, (|c.primP N l t z z'| + l * |c.primB N l t z z'| +
          ‖c.gP N l t z z'‖) ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * (l * tauScale N)) ∧
      (∀ z, (N : ℝ) ^ 2 * ∫ z', (|c.primP N l t z z'| + l * |c.primB N l t z z'|) ^ 2
          ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * l) ∧
      (∀ z', (N : ℝ) ^ 2 * ∫ z, (|c.primP N l t z z'| + l * |c.primB N l t z z'|) ^ 2
          ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * l) := by
  sorry

end CoulombCutoff
