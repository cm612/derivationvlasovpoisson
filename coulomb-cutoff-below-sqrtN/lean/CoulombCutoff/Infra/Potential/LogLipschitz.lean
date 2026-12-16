module

public import CoulombCutoff.Infra.Potential.SupBound

/-!
# Log-Lipschitz modulus of `K ∗ ρ`

Infrastructure I3, node A.I3.3 (PLAN §3). Realises "the usual modulus `C r (1 + |log r|)` of the
field" (rev4 L279-295), `r = |x - y|`; serves the Osgood uniqueness A.I1.6 and the Hölder
continuity of the characteristics (A.I4.1, A.I4.5).
Lean form: one universal constant `C₁` (the constant is absolute: split the integral at `2r` and
at `1`, plus the sup bound for `r ≥ 1/2`), valid for all `x, y`.

Main declarations: `kernelConv_logLipschitz`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I3.3 (I3 log-Lipschitz): there is an absolute `C₁` with
`‖K∗ρ(x) - K∗ρ(y)‖ ≤ C₁ |ω| (‖ρ‖∞ + ‖ρ‖₁) r (1 + |log r|)`, `r = ‖x - y‖`. -/
theorem kernelConv_logLipschitz :
    ∃ C₁ : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      ∀ x y : Pos, ‖kernelConv ω ρ x - kernelConv ω ρ y‖ ≤
        C₁ * |ω| * (R + ∫ z, |ρ z|) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by
  sorry

end CoulombCutoff
