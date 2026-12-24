module

public import ChaosF.Setting.General

/-! # Part F, Section 13: the force with an arbitrary `σ_*` and radius `ε ≥ 0`, the tail event, the times (definitions used by
`Final/Barrier.lean` and by its proof files; moved here verbatim from that file). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- `g(r) = ζ(r) r^{1-σ} + (1-ζ(r)) r^{-2}` with an arbitrary `σ = σ_*`. -/
noncomputable def barrierProfile (σ : ℝ) (ζ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ζ r * r ^ (1 - σ) + (1 - ζ r) * r ^ (-2 : ℝ)

/-- `K_ε` of `eq:core` with an arbitrary `σ_*`; the uncut kernel `x/|x|³` for `ε = 0`. -/
noncomputable def barrierForce (σ : ℝ) (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : Pos :=
  if ε = 0 then CoulombCutoff.coulombKernel 1 x
  else if x = 0 then 0 else (ε ^ (-2 : ℝ) * barrierProfile σ ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x)

/-- For `σ = σ_* = 10^-6` and `ε ≠ 0` this is the force of the main theorem. -/
theorem barrierForce_core (ζ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) : barrierForce sigmaStar ζ ε = coreForce ζ ε := by
  funext x; simp only [barrierForce, ite_eq_right hε]; rfl

theorem barrierForce_zero (σ : ℝ) (ζ : ℝ → ℝ) : barrierForce σ ζ 0 = CoulombCutoff.coulombKernel 1 := by
  funext x; simp [barrierForce]

/-- `P{Λ(t) > a} ≥ b`, with a measurable event inside `{Λ(t) > a}`. -/
def LikelihoodTail (N : ℕ) (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t a : ℝ) (b : ℝ) : Prop :=
  ∃ S : Set (Config N), MeasurableSet S ∧ S ⊆ {Z | a < General.likelihood K f t Z} ∧
    ENNReal.ofReal b ≤ (productLaw f 0 N) S

/-- Deterministic times `t_N ↓ 0`. -/
def TimesToZero (t : ℕ → ℝ) : Prop :=
  (∀ N, 1 ≤ N → 0 < t N) ∧ StrictAntiOn t (Ici 1) ∧ Tendsto t atTop (𝓝 0)

end ChaosF
