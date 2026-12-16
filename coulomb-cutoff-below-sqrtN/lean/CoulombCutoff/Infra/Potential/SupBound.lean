module

public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-!
# Sup bound for `K ∗ ρ`

Infrastructure I3, node A.I3.2 (PLAN §3). Realises "splitting the field integral at radius one
gives bounded acceleration" (rev4 L279-295), i.e. `‖E‖∞ ≲ ‖ρ‖₁ + ‖ρ‖∞` (R4.2.1, E4).
Lean form with explicit constants and an arbitrary splitting radius `r > 0`:
`‖K ∗ ρ (x)‖ ≤ |ω| (4π r ‖ρ‖∞ + r⁻² ‖ρ‖₁)`; `r = 1` gives the printed estimate.

Main declarations: `integrable_kernelConv_integrand`, `norm_kernelConv_le`,
`norm_kernelConv_le_one`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I3.2: for `ρ ∈ L¹ ∩ L^∞`, `y ↦ ρ(y) K(x - y)` is integrable. -/
theorem integrable_kernelConv_integrand (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hρ : Integrable ρ)
    (hR : ∀ x, |ρ x| ≤ R) (x : Pos) :
    Integrable (fun y => ρ y • coulombKernel ω (x - y)) := by
  sorry

/-- A.I3.2 (I3 sup bound): `‖K ∗ ρ (x)‖ ≤ |ω| (4π r R + r⁻² ‖ρ‖₁)` for every `r > 0`, where
`|ρ| ≤ R` and `‖ρ‖₁ = ∫ |ρ|`. -/
theorem norm_kernelConv_le (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hρ : Integrable ρ)
    (hR : ∀ x, |ρ x| ≤ R) {r : ℝ} (hr : 0 < r) (x : Pos) :
    ‖kernelConv ω ρ x‖ ≤ |ω| * (4 * Real.pi * r * R + (r ^ 2)⁻¹ * ∫ y, |ρ y|) := by
  sorry

/-- A.I3.2: the printed form (`r = 1`): `‖K ∗ ρ‖∞ ≤ |ω| (4π ‖ρ‖∞ + ‖ρ‖₁)`. -/
theorem norm_kernelConv_le_one (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hρ : Integrable ρ)
    (hR : ∀ x, |ρ x| ≤ R) (x : Pos) :
    ‖kernelConv ω ρ x‖ ≤ |ω| * (4 * Real.pi * R + ∫ y, |ρ y|) := by
  sorry

end CoulombCutoff
