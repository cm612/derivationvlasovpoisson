module

public import CoulombCutoff.Infra.Potential.SupBound
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Derivatives of `K ∗ ρ` moved onto `ρ`

Infrastructure I3, node A.I3.4 (PLAN §3). Realises "derivatives of `K ∗ ρ` fall on `ρ`":
`∇(K ∗ ρ) = K ∗ ∇ρ` (rev4 L279-295; R4.2.3 centring by integration by parts).
Lean form: for `ρ ∈ C¹`, with `ρ` and `∇ρ` bounded and integrable (`ρ` not compactly supported),
`K ∗ ρ` is differentiable and `fderiv (K∗ρ) x v = ∫ (∂_v ρ)(y) K(x - y) dy`.

Main declarations: `differentiableAt_kernelConv`, `fderiv_kernelConv_apply`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I3.4: `K ∗ ρ` is differentiable for `ρ ∈ C¹` with `ρ, ∇ρ` bounded and integrable. -/
theorem differentiableAt_kernelConv (ω : ℝ) {ρ : Pos → ℝ} {R R₁ : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hint : Integrable ρ) (hint' : Integrable (fun y => fderiv ℝ ρ y))
    (hR : ∀ x, |ρ x| ≤ R) (hR₁ : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) (x : Pos) :
    DifferentiableAt ℝ (kernelConv ω ρ) x := by
  sorry

/-- A.I3.4 (I3, derivatives onto `ρ`): `∇(K∗ρ)(x) v = ∫ (∇ρ(y) v) K(x - y) dy`, i.e.
`∇(K∗ρ) = K ∗ ∇ρ`. -/
theorem fderiv_kernelConv_apply (ω : ℝ) {ρ : Pos → ℝ} {R R₁ : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hint : Integrable ρ) (hint' : Integrable (fun y => fderiv ℝ ρ y))
    (hR : ∀ x, |ρ x| ≤ R) (hR₁ : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) (x v : Pos) :
    fderiv ℝ (kernelConv ω ρ) x v = ∫ y, (fderiv ℝ ρ y v) • coulombKernel ω (x - y) := by
  sorry

end CoulombCutoff
