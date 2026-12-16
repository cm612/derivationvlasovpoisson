module

public import CoulombCutoff.Short.S3Product.OmitGreedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 4, step (3): the bases are at most `D₀^{-1/3}`

Realises step (3) of the proof of Lemma 4 (rev4 L447-448 "every base is at most `D₀^{-1/3}` for large
`N`"; node A.S3.11; Q8: asserted, not proved). With `D₀ = N^{1/200}`, `k = ⌈√D₀/u⌉`,
`π = min(1, Λ/(N u))`, `Λ ≤ C₁ (log N)^{C₁}`: `e N π / k ≤ e Λ/√D₀ ≤ D₀^{-1/3}` for `N` large and all
levels `N^{-3} ≤ u ≤ 2` (when `π = 1` one has `u ≤ Λ/N`, hence `N/k ≤ N u/√D₀ ≤ Λ/√D₀`).
Lean form: purely numerical, over all `u = omitLevel m`, `m < omitLevelCount N`.

Main declarations: `omit_base_le`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Step (3) (A.S3.11; Q8).** For every `C₁` there is `N₀` such that for `N ≥ N₀`, every
`1 ≤ Λ ≤ C₁ (log N)^{C₁}` and every level `m < omitLevelCount N`:
`e N min(1, Λ/(N u_m)) / k(u_m) ≤ D₀^{-1/3}` with `D₀ = N^{1/200}`. -/
theorem omit_base_le (C₁ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Λ : ℝ, 1 ≤ Λ → Λ ≤ C₁ * Real.log N ^ C₁ →
      ∀ m : ℕ, m < omitLevelCount N →
        Real.exp 1 * N * min 1 (Λ / (N * omitLevel m)) /
            omitGroupSize (D0Scale N) (omitLevel m) ≤ D0Scale N ^ (-(1 / 3 : ℝ)) := by
  sorry

end CoulombCutoff
