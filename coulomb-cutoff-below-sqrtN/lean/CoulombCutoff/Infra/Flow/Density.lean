module

public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Setting.Densities

/-!
# The joint density `F_N` is the density of the law of `Z(t)`

Infrastructure I2, nodes A.I2.5, A.I2.6 (PLAN §3, S6). Realises rev4 R4.2.2 ("`F_N` is constant
along the flow") and the statement-layer clause that `F_N(t)` is the density of the law of the
particle system at time `t` (used in eq:transfer R4.2.7, in the entropy identity
`Ent = E λ` of R4.2.9 and in the exchangeability of A.I6.10).
Lean form: with `F_N(t, Z) = ∏ f_in((Φ_{-t} Z)_i)` (A.Set.15, not defined explicitly in the paper).
Hypotheses: `f_in` measurable and nonnegative, the flow of a cutoff kernel with `ε > 0`.

Main declarations: `law_eq_withDensity_jointDensity`, `jointDensity_zero`,
`jointDensity_comp_flow`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I2.5 (S6 clause, Liouville): the law of `Z(t)` under the product initial law has density
`F_N(t)` with respect to Lebesgue measure. -/
theorem law_eq_withDensity_jointDensity {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {fin : Phase → ℝ} (hmeas : Measurable fin)
    (hnn : ∀ z, 0 ≤ fin z) (t : ℝ) :
    (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)) := by
  sorry

/-- A.I2.6 (R4.2.2): `F_N(0, Z) = ∏ f_in(Z_i)`. -/
theorem jointDensity_zero {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ) (Z : Config N) :
    jointDensity Φ fin 0 Z = ∏ i, fin (Z i) := by
  sorry

/-- A.I2.6 (R4.2.2, `F_N` is constant along the flow): `F_N(t, Φ_t Z₀) = ∏ f_in((Z₀)_i)`. -/
theorem jointDensity_comp_flow {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ) (t : ℝ) (Z₀ : Config N) :
    jointDensity Φ fin t (Φ t Z₀) = ∏ i, fin (Z₀ i) := by
  sorry

end CoulombCutoff
