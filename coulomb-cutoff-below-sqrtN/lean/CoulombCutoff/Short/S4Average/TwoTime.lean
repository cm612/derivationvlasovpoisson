module

public import CoulombCutoff.Short.S4Average.Defs

/-!
# The two-time integral

Realises rev4 L670-680 (node A.S4.18; R4.4.17a): with `k_a(s) := (ε + |R_s|)^{-a}`, for `a = 2, 3`
and `0 ≤ s ≤ τ`, `∫ k_2(0) k_a(s) dμ(z') ≲ (ε + s)^{1-a}`.  "Indeed the conditional probability of
visits to radii `r, r'` at times `0, s` is bounded by `C min(r³, r'³, r³ r'³/s³)`; for the last bound
use `∂_{v'} x'_s = s (Id + O(s²))` (`dvFlow_approx`) and bounded phase density.  Sum on dyadic radii
between `ε` and one, using the last bound when both radii are below `s`."
Lean form: for every `z`, `t ∈ [0,T]`, `s ∈ [0, τ]`, the integral in `z'` against `μ_t` is
`≤ C (log N)^κ (ε + s)^{1-a}` (the paper's `≲` with logs: the dyadic sum costs `log N`).
Remark on `dvFlow_approx` (`Infra/Flow/Variation.lean`): its constant is
`‖∂_v x_{t₀+s} - s Id‖ ≤ L |s|³` under `L s² ≤ 1`, matching the paper's `s (Id + O(s²))` with `O`
constant `L`, the Lipschitz constant of `E`: no mismatch.

Main declaration: `two_time_integral_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Two-time integral** (A.S4.18; R4.4.17a). -/
theorem two_time_integral_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₈ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) (tauScale N), ∀ a : ℕ, (a = 2 ∨ a = 3) →
    ∀ z : Phase,
      ∫ z', (shortCutoff N + ‖c.relPos t 0 z z'‖) ^ (-(2 : ℝ)) *
          (shortCutoff N + ‖c.relPos t s z z'‖) ^ (-(a : ℝ)) ∂(vlasovMeasure c.f t) ≤
        C₁₈ * Real.log N ^ κ * (shortCutoff N + s) ^ (1 - (a : ℝ)) := by
  sorry

end CoulombCutoff
