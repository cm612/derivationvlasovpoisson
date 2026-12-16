module

public import CoulombCutoff.Short.S4Average.Defs

/-!
# Visits and projection

Realises the display after `eq:translation` (rev4 L523-532; node A.S4.3; R4.4.3): with
`R_s = x_s - x'_s`, `u = v - v'`, a visit to `|R_s| ≤ C r` during `[0, l]` implies
`|R_0| ≲ r + l|u|` and `sup_{0≤s≤l} |Ṙ_s - u| ≲ l (r + l|u|)` ("integrating the Lipschitz field
twice"); if `|u| ≥ r` the duration of the visits is at most `C r/|u|` for `N` large.
Lean form: `l ≤ τ = N^{-2/15}`; for each visit constant `Cv ≥ 1` there are `C₃`, `N₀` depending only
on `Cv, χ, ω, T, c', C, Ψ`.  The duration is the Lebesgue measure of
`{s ∈ [0,l] | |R_s| ≤ Cv r}` (the Lipschitz bound `‖∇E_t‖ ≤ C` comes from `VPBounds`).
Differs from the paper: `Ṙ_s` is `AvgCtx.relVel`, the exact velocity difference.

Main declaration: `visit_projection`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Visits** (A.S4.3; R4.4.3). -/
theorem visit_projection :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₃ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ l : ℝ, 0 < l → l ≤ tauScale N → ∀ r : ℝ, 0 < r → ∀ z z' : Phase,
      (∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ Cv * r) →
        ‖z.1 - z'.1‖ ≤ C₃ * (r + l * ‖z.2 - z'.2‖) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) l,
          ‖c.relVel t s z z' - (z.2 - z'.2)‖ ≤ C₃ * l * (r + l * ‖z.2 - z'.2‖)) ∧
        (r ≤ ‖z.2 - z'.2‖ →
          volume {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖c.relPos t s z z'‖ ≤ Cv * r} ≤
            ENNReal.ofReal (C₃ * r / ‖z.2 - z'.2‖)) := by
  sorry

end CoulombCutoff
