module

public import CoulombCutoff.Short.S4Average.Hdef

/-!
# A visit forces `H` to be large: `eq:visit`

Realises `eq:visit` (rev4 (4.6), L584-588; node A.S4.8; R4.4.8): a visit to radius `C r` during
`[0, τ]` with `r ≤ 2τ` implies `H ≳ min(1, r₀²/r²)/⟨u⟩` "by integration over a time
`c max(r, r₀)/⟨u⟩` about the visit".
Lean form: for each visit constant `Cv ≥ 1` there are `c₈ > 0`, `N₀` with, for `ε ≤ r ≤ 2τ`,
`∃ s ∈ [0,τ], |R_s| ≤ Cv r → c₈ min(1, r₀²/r²)/⟨u⟩ ≤ H(z,z')`, `u = v - v'`.
Differs from the paper: the range of `r` includes `r = ε` (the innermost ball).

Main declaration: `visit_implies_H`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **`eq:visit`** (A.S4.8; R4.4.8). -/
theorem visit_implies_H :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ Cv : ℝ, 1 ≤ Cv → ∃ c₈ : ℝ, 0 < c₈ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ r : ℝ, shortCutoff N ≤ r → r ≤ 2 * tauScale N → ∀ z z' : Phase,
      (∃ s ∈ Set.Icc (0 : ℝ) (tauScale N), ‖c.relPos t s z z'‖ ≤ Cv * r) →
        c₈ * min 1 (r0Scale N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2) ≤ c.Hvisit N t z z' := by
  sorry

end CoulombCutoff
