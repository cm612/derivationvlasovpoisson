module

public import CoulombCutoff.Infra.Potential.Holder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Bounded second derivatives of `E`

Infrastructure I3, node A.I3.6 (PLAN §3). Realises "A second application of the Poisson estimates
bounds `∇²E_t`" (rev4 L279-295; R4.2.1 `‖E_t‖_{C_b²} ≲ 1`; Remark 7 `b ∈ C_b²`):
for `ρ ∈ C^{1,α}`, `∇E = K ∗ ∇ρ` (A.I3.4) and the Hölder estimate A.I3.5 applied to the
components `∂_k ρ` gives `E ∈ C²` with `‖∇²E‖∞ ≲ ‖∇ρ‖∞ + [∇ρ]_α + ‖∇ρ‖₁`.
Lean form: `∃ C` depending only on `α`; `ρ` is bounded and integrable (needed for A.I3.4), and the
bound involves only `∇ρ`.

Main declarations: `norm_iteratedFDeriv_two_kernelConv_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I3.6 (I3, `∇²E` bounded): for `α ∈ (0,1)` there is `C` such that for every `ω` and `ρ ∈ C¹`
with `ρ`, `∇ρ` bounded and integrable and `∇ρ` `α`-Hölder (constant `H₁`), `K ∗ ρ ∈ C²` and
`‖∇²(K∗ρ)(x)‖ ≤ C |ω| (R₁ + H₁ + ‖∇ρ‖₁)`. -/
theorem norm_iteratedFDeriv_two_kernelConv_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R R₁ H₁ : ℝ), ContDiff ℝ 1 ρ → Integrable ρ →
      Integrable (fun y => fderiv ℝ ρ y) → (∀ x, |ρ x| ≤ R) → (∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) →
      (∀ x y, ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤ H₁ * ‖x - y‖ ^ α) →
      ContDiff ℝ 2 (kernelConv ω ρ) ∧
      ∀ x : Pos, ‖iteratedFDeriv ℝ 2 (kernelConv ω ρ) x‖ ≤
        C * |ω| * (R₁ + H₁ + ∫ z, ‖fderiv ℝ ρ z‖) := by
  sorry

end CoulombCutoff
