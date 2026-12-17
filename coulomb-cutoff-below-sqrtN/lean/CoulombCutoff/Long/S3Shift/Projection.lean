module

public import CoulombCutoff.Long.S3Shift.Two
public import CoulombCutoff.Short.S4Average.Visits

/-!
# Visits and projection: `eq:projection` (rev3 §3.1)

Realises `eq:projection` of rev3 (L932-938, R3.3.2; node B.3.2; = rev4 A.S4.3 `visit_projection`):
a visit to `|R_s| ≤ C r` in `|s| ≤ l ≤ 2 τ log² N` implies `|R_0| ≲ r + l|u|` and
`sup_{|s| ≤ l} |Ṙ_s - u| ≲ l (r + l|u|)`, `u = v - v'`; when `|u| ≥ r` the duration of the visits
is at most `C r/|u|`.

Lean form: as `visit_projection` with the two-sided time window `s ∈ [-l, l]` (rev3) instead of
`[0, l]` (rev4), `l ≤ 2 τ log² N` with `τ = tauLong`, relative path from `shiftCtx`; the constant
`C₃` depends on the data and `C_v ≥ 1` (the visit constant `C`), `N₀` likewise. Differs from the
paper: all `l > 0`, `r > 0`; the duration is the Lebesgue measure of `{s ∈ [-l, l] : |R_s| ≤ C r}`.

Main declarations: `visit_projection_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:projection`** (rev3 L932-938, R3.3.2; B.3.2). -/
theorem visit_projection_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₃ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ l : ℝ, 0 < l → l ≤ 2 * tauLong β κ N * Real.log N ^ 2 → ∀ r : ℝ, 0 < r →
    ∀ z z' : Phase,
      (∃ s ∈ Set.Icc (-l) l,
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t s z z'‖ ≤ Cv * r) →
        ‖z.1 - z'.1‖ ≤ C₃ * (r + l * ‖z.2 - z'.2‖) ∧
        (∀ s ∈ Set.Icc (-l) l,
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relVel t s z z' - (z.2 - z'.2)‖ ≤
            C₃ * l * (r + l * ‖z.2 - z'.2‖)) ∧
        (r ≤ ‖z.2 - z'.2‖ →
          volume {s : ℝ | s ∈ Set.Icc (-l) l ∧
              ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t s z z'‖ ≤ Cv * r} ≤
            ENNReal.ofReal (C₃ * r / ‖z.2 - z'.2‖)) := by
  sorry

end CoulombCutoff
