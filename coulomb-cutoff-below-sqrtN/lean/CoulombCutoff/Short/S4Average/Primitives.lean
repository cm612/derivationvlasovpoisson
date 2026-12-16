module

public import CoulombCutoff.Short.S4Average.Defs

/-!
# Centring of the primitives (`eq:primitive`)

Realises the sentence after `eq:primitive` (rev4 (4.1), L504-505; node A.S4.1; R4.4.1): `P^l` and
`B^l` are centred in both variables with respect to `μ_t = f_t dz`, "since `φ_{t+s,t}` transports
`μ_t` to `μ_{t+s}`" (A.I4.3) and `U_{t+s}` is centred for `μ_{t+s}`.
The definitions `AvgCtx.primP`, `AvgCtx.primB`, `gradV`, `AvgCtx.gP` are in `Defs.lean`.
Lean form: for `t ∈ [0,T]`, `0 < l ≤ 1` (so that `t + s ∈ [-1, T+1]`) and every `N ≥ 1`; no
constants.  Differs from the paper: none.

Main declaration: `centred_primitive`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Centring of `P^l`, `B^l`** (`eq:primitive`, R4.4.1; A.S4.1). -/
theorem centred_primitive :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 1 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ l : ℝ, 0 < l → l ≤ 1 →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z', ∫ z, c.primP N l t z z' ∂(vlasovMeasure c.f t) = 0) ∧
      (∀ z, ∫ z', c.primP N l t z z' ∂(vlasovMeasure c.f t) = 0) ∧
      (∀ z', ∫ z, c.primB N l t z z' ∂(vlasovMeasure c.f t) = 0) ∧
      (∀ z, ∫ z', c.primB N l t z z' ∂(vlasovMeasure c.f t) = 0) := by
  sorry

end CoulombCutoff
