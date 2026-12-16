module

public import CoulombCutoff.Short.S4Average.Defs

/-!
# The kernel `Γ`

Realises the definition and bounds at rev4 L603-610 (node A.S4.11; R4.4.11): with `g := g^τ`,
`Γ(y,y') := N ∫ |g(y,z)| |g(y',z)| dμ(z)`; by `eq:caps` and `eq:rows`,
`‖Γ‖_∞ ≲ τ³ M` and `N ‖Γ‖_{row,1} ≲ τ⁴`.
Lean form: `AvgCtx.Gamma`; the bounds are `≤ C (log N)^κ τ³ M` and `≤ C (log N)^κ τ⁴`
(row in the first variable; `Γ` is symmetric by definition).
Differs from the paper: none.

Main declarations: `AvgCtx.Gamma`, `Gamma_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `Γ(y,y') = N ∫ |g^τ(y,z)| |g^τ(y',z)| dμ_t(z)` (A.S4.11). -/
noncomputable def AvgCtx.Gamma (c : AvgCtx) (N : ℕ) (t : ℝ) (y y' : Phase) : ℝ :=
  N * ∫ z, ‖c.gP N (tauScale N) t y z‖ * ‖c.gP N (tauScale N) t y' z‖ ∂(vlasovMeasure c.f t)

/-- **Bounds on `Γ`** (A.S4.11; R4.4.11): `0 ≤ Γ ≤ C (log N)^κ τ³ M` and
`N ∫ Γ(y, y') dμ(y') ≤ C (log N)^κ τ⁴`. -/
theorem Gamma_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₁ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ y y', 0 ≤ c.Gamma N t y y' ∧
        c.Gamma N t y y' ≤ C₁₁ * Real.log N ^ κ * tauScale N ^ 3 * Mscale N) ∧
      (∀ y, (N : ℝ) * ∫ y', c.Gamma N t y y' ∂(vlasovMeasure c.f t) ≤
        C₁₁ * Real.log N ^ κ * tauScale N ^ 4) := by
  sorry

end CoulombCutoff
