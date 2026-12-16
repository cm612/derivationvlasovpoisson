module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Pairs

/-!
# Centring of the primitives (`eq:primitive`)

Realises the sentence after `eq:primitive` (rev4 (4.1), L504-505; node A.S4.1; R4.4.1): `P^l` and
`B^l` are centred in both variables with respect to `μ_t = f_t dz`, "since `φ_{t+s,t}` transports
`μ_t` to `μ_{t+s}`" (A.I4.3) and `U_{t+s}` is centred for `μ_{t+s}`.
The definitions `AvgCtx.primP`, `AvgCtx.primB`, `gradV`, `AvgCtx.gP` are in `Defs.lean`.
Lean form: for `t ∈ [0,T]`, `0 < l ≤ 1` (so that `t + s ∈ [-1, T+1]`) and every `N ≥ 1`; no
constants.  Differs from the paper: none.  Proof: `weighted_centred` (Pairs; transport of `μ_t`
and Fubini) for the second variable, `weighted_symm` (`K^τ` odd) for the first.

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
  intro χ hχ ω hω T _ c' _ C Ψ N hN1 c hc l hl0 hl1 t ht
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hQc := Ktau_continuous hχ hc1 hN1
  have hQo := Ktau_odd c N
  obtain ⟨hKb, -⟩ := Ktau_bound_lipschitz hχ |>.choose_spec.2 c hc1 ω hω hc2 N hN1
  have hw1 : Continuous fun s : ℝ => 1 - s / l := continuous_const.sub (continuous_id.div_const _)
  have hPcen : ∀ z, ∫ z', c.primP N l t z z' ∂(vlasovMeasure c.f t) = 0 := by
    intro z
    simp_rw [primP_eq]
    rw [integral_const_mul, weighted_centred hω hc2 adm ht hl0 hl1 hQc hKb hw1 z, mul_zero]
  have hBcen : ∀ z, ∫ z', c.primB N l t z z' ∂(vlasovMeasure c.f t) = 0 := by
    intro z
    simp_rw [primB_eq]
    rw [integral_const_mul, weighted_centred hω hc2 adm ht hl0 hl1 hQc hKb continuous_const z,
      mul_zero]
  refine ⟨fun z' => ?_, hPcen, fun z' => ?_, hBcen⟩
  · have : ∀ z, c.primP N l t z z' = c.primP N l t z' z := fun z => by
      rw [primP_eq, primP_eq, weighted_symm hQo]
    simp_rw [this]; exact hPcen z'
  · have : ∀ z, c.primB N l t z z' = c.primB N l t z' z := fun z => by
      rw [primB_eq, primB_eq, weighted_symm hQo]
    simp_rw [this]; exact hBcen z'
end CoulombCutoff
