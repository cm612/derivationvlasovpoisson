module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Bounds
public import CoulombCutoff.Short.S4Average.TwoTime

/-!
# Two estimates along characteristics: `eq:two` (rev3 §3.1)

Realises `eq:two` of rev3 (L913-930, R3.3.1; node B.3.1): for `z_s = (x_s, v_s) = φ_{t+s,t}(z)`,
`R_s = x_s - x'_s`, `k_j(s) = (ε + |R_s|)^{-j}`, `j, l ∈ {2, 3}`, `|s|, |s'| ≤ 2τ log² N`:
`∫ k_j(s) k_l(s') dμ(z') ≾ (ε + |s - s'|)^{3-j-l}`, `μ = μ_t = g_t dz`. It generalises rev4
A.S4.18 (`two_time_integral_le`: `μ = f_t dz`, `s ∈ [0, τ]`, `s' = 0`, `ε = N^{-51/100}`).

Lean form: the context `shiftCtx ω χ g f φ : AvgCtx` (Stage A bundle: sign, cutoff profile `χ`,
`ψ = score g`, solution `f`, characteristics `φ`) supplies the path `z_s` (`pathAt`) and
`R_s` (`relPos c t s z z'`); `μ_t = vlasovMeasure g t`. "`≾`" is "`≲_σ L^σ` for every `σ > 0`" (D16):
the constant `C_σ` and the threshold `N₀` are chosen after `σ` and before `f, φ, N, t, s, s', z`.
Differs from the paper: `t ∈ [0, T]` (the paper: a fixed time); the profile `χ` is carried by the
context only and plays no role here; `N ≥ N₀` is needed for `2 τ log² N ≤ 1`.

Main declarations: `shiftCtx`, `two_time_integral_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Stage A bundle `AvgCtx` for the long paper: sign `ω`, profile `χ`, `ψ = score g`
(the paper's `ψ_t = ∇_v log g_t`), solution `f` and its characteristics `φ` (B.3.1). -/
noncomputable def shiftCtx (ω : ℝ) (χ : ℝ → ℝ) (g f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : AvgCtx :=
  { ω := ω, χ := χ, ψ := score g, f := f, φ := φ }

/-- **`eq:two`** (rev3 L918-930, R3.3.1; B.3.1; generalises A.S4.18). -/
theorem two_time_integral_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ s s' : ℝ, |s| ≤ 2 * tauLong β κ N * Real.log N ^ 2 →
      |s'| ≤ 2 * tauLong β κ N * Real.log N ^ 2 → ∀ j l : ℕ, (j = 2 ∨ j = 3) → (l = 2 ∨ l = 3) →
    ∀ z : Phase,
      ∫ z', (cutoffScale β N + ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos
              t s z z'‖) ^ (-(j : ℝ)) *
          (cutoffScale β N + ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos
              t s' z z'‖) ^ (-(l : ℝ))
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
        Cσ * lScale N ^ σ * (cutoffScale β N + |s - s'|) ^ (3 - (j : ℝ) - l) := by
  sorry

end CoulombCutoff
