module

public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Osgood uniqueness for log-Lipschitz fields

Infrastructure I1, node A.I1.6 (PLAN §3). Serves A.I4.1 (rev4 L279-295: a classical solution has
bounded density, hence a field `E_t` with modulus `C r (1 + |log r|)` only, not Lipschitz).
Lean form: two solutions of `ẏ = F(t, y)` through the same point agree on all of `ℝ`, if
`‖F t x - F t y‖ ≤ C r (1 + |log r|)`, `r = ‖x - y‖` (for `r = 0` both sides vanish).
NOTE (REVIEW_FINDINGS F6/F7): this node currently has no user: a classical solution has a `C¹`
field, so characteristics are classical. The statement is kept, unused.
Not in Mathlib; Osgood criterion `∫₀ dr / (r (1 + |log r|)) = ∞`.

Main declarations: `ode_unique_of_logLipschitz`.
-/

@[expose] public section

namespace CoulombCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A.I1.6 (Osgood): uniqueness of solutions of `ẏ = F(t, y)` for `F` with log-Lipschitz modulus
`C r (1 + |log r|)`, uniform in `t`. -/
theorem ode_unique_of_logLipschitz {C : ℝ} {F : ℝ → E → E}
    (hF : ∀ t x y, ‖F t x - F t y‖ ≤ C * ‖x - y‖ * (1 + |Real.log ‖x - y‖|))
    {γ₁ γ₂ : ℝ → E} (h₁ : ∀ t, HasDerivAt γ₁ (F t (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (F t (γ₂ t)) t) (t₀ : ℝ) (h0 : γ₁ t₀ = γ₂ t₀) : γ₁ = γ₂ := by
  sorry

end CoulombCutoff
