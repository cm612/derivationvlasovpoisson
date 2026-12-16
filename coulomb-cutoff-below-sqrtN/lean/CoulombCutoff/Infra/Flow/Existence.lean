module

public import CoulombCutoff.Setting.ParticleSystem
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Global flows of Lipschitz vector fields

Infrastructure I1, node A.I1.1 (PLAN §3). Realises the existence of the particle flow of rev4
`eq:particles` (R4.1.3, used in rev4 Theorem 1, `theo:main`, and in the definition of `F_N` of
R4.2.2) and of the characteristics of R4.4.3.
Lean form: the flow of an autonomous globally Lipschitz field `F : E → E` on a finite-dimensional
real normed space, as a predicate `IsFlow F Φ` (no `Classical.choose` in statements); the field
`particleField Kε` of the cutoff particle system is Lipschitz, so `IsParticleFlow` is non-vacuous.
Differs from the paper: the paper takes existence for granted (Lipschitz field).

Main declarations: `IsFlow`, `exists_flow_of_lipschitz`, `isParticleFlow_iff_isFlow`,
`particleField_sub_le`, `exists_particleFlow`.
-/

@[expose] public section

namespace CoulombCutoff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Φ t x` is the value at time `t ∈ ℝ` of the solution of `ẏ = F(y)` started at `x`
(infrastructure I1, A.I1.1). -/
structure IsFlow (F : E → E) (Φ : ℝ → E → E) : Prop where
  /-- Initial condition. -/
  zero : ∀ x, Φ 0 x = x
  /-- The ODE, for all times. -/
  deriv : ∀ x t, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t

/-- A.I1.1 (I1; serves rev4 Theorem 1 and R4.4.3): a globally Lipschitz field on a
finite-dimensional real normed space has a global flow. -/
theorem exists_flow_of_lipschitz [FiniteDimensional ℝ E] {K : NNReal} {F : E → E}
    (hF : LipschitzWith K F) : ∃ Φ : ℝ → E → E, IsFlow F Φ := by
  sorry

end General

/-- A.Set.7 / A.I1.1: `IsParticleFlow` is `IsFlow` of `particleField` (rev4 `eq:particles`). -/
theorem isParticleFlow_iff_isFlow {N : ℕ} (Kε : Pos → Pos) (Φ : ℝ → Config N → Config N) :
    IsParticleFlow Kε Φ ↔ IsFlow (particleField Kε) Φ := by
  sorry

/-- A.I1.1 (rev4 `eq:particles`, R4.1.3): the particle field of a cutoff kernel with
`0 < ε`, `0 ≤ C₀` is globally Lipschitz in the sup norm of `Config N`, with constant
`1 + 2 C₀ ε⁻³` (velocity component `1`; force component `(N-1)/N · 2 C₀ ε⁻³ ≤ 2 C₀ ε⁻³`). -/
theorem particleField_sub_le {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    (hK : IsCutoffKernel ω ε C₀ Kε) (Z Z' : Config N) :
    ‖particleField Kε Z - particleField Kε Z'‖ ≤ (1 + 2 * C₀ * (ε ^ 3)⁻¹) * ‖Z - Z'‖ := by
  sorry

/-- A.I1.1 (non-vacuity of A.Set.7, rev4 `eq:particles`): the particle flow exists for every
cutoff kernel of the class `eq:core` with `ε > 0`. -/
theorem exists_particleFlow {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    (hK : IsCutoffKernel ω ε C₀ Kε) : ∃ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ := by
  sorry

end CoulombCutoff
