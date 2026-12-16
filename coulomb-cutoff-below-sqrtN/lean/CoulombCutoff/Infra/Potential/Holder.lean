module

public import CoulombCutoff.Infra.Potential.Derivative

/-!
# Hölder estimate for `∇E`

Infrastructure I3, node A.I3.5 (PLAN §3). Realises "Poisson estimates give a bounded Hölder
gradient of the field" (rev4 L279-295; Gilbarg--Trudinger Lemma 4.4): if `ρ` is bounded, integrable
and `α`-Hölder, `0 < α < 1`, then `E = K ∗ ρ` is `C¹` and `∇E` is `α`-Hölder.
Here `∇E` is a singular integral of `ρ` (kernel `∇K` has zero spherical mean), so no derivative of
`ρ` is assumed. Not valid for `α = 1` (logarithmic loss) or `α = 0`.
Lean form: `∃ C` depending only on `α` (quantifier order), with the dependence on `ρ` explicit and
linear: `C |ω| (‖ρ‖∞ + [ρ]_α + ‖ρ‖₁)`; the global estimate holds since for `‖x - y‖ ≥ 1` it follows
from the sup bound on `∇E`.

Main declarations: `holder_fderiv_kernelConv`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I3.5 (I3, Hölder estimate for `∇E`): for `α ∈ (0,1)` there is `C` such that for every
`ω`, every integrable `ρ` with `|ρ| ≤ R` and `|ρ(x) - ρ(y)| ≤ H |x - y|^α`, `K ∗ ρ` is `C¹` and
`‖∇(K∗ρ)(x) - ∇(K∗ρ)(y)‖ ≤ C |ω| (R + H + ‖ρ‖₁) ‖x - y‖^α`. -/
theorem holder_fderiv_kernelConv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) →
      ContDiff ℝ 1 (kernelConv ω ρ) ∧
      ∀ x y : Pos, ‖fderiv ℝ (kernelConv ω ρ) x - fderiv ℝ (kernelConv ω ρ) y‖ ≤
        C * |ω| * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α := by
  sorry

end CoulombCutoff
