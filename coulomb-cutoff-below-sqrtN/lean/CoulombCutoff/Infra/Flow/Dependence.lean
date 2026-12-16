module

public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Continuous dependence on initial data

Infrastructure I1, node A.I1.4 (PLAN §3). Serves R4.4.3 (Lipschitz dependence of the particle and
Vlasov flows on initial data) and A.S4.3.
Lean form: Gronwall bounds `‖Φ t x - Φ t y‖ ≤ exp(K|t|) ‖x - y‖`, for the autonomous flow and for
the two-parameter flow, and joint continuity.

Main declarations: `flow_lipschitz_in_initial`, `timedepFlow_lipschitz_in_initial`,
`continuous_flow`.
-/

@[expose] public section

namespace CoulombCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A.I1.4 (I1, Gronwall): `‖Φ t x - Φ t y‖ ≤ e^{K|t|} ‖x - y‖` for a `K`-Lipschitz field. -/
theorem flow_lipschitz_in_initial {K : NNReal} {F : E → E} (hF : LipschitzWith K F)
    {Φ : ℝ → E → E} (hΦ : IsFlow F Φ) (t : ℝ) (x y : E) :
    ‖Φ t x - Φ t y‖ ≤ Real.exp (K * |t|) * ‖x - y‖ := by
  sorry

/-- A.I1.4: joint continuity of `(t, x) ↦ Φ t x`. -/
theorem continuous_flow {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) : Continuous (Function.uncurry Φ) := by
  sorry

/-- A.I1.4 (time-dependent; serves R4.4.1, R4.4.3, A.S4.3):
`‖φ t s x - φ t s y‖ ≤ e^{K|t-s|} ‖x - y‖`. -/
theorem timedepFlow_lipschitz_in_initial {K : NNReal} {F : ℝ → E → E}
    (hF : ∀ t, LipschitzWith K (F t)) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (t s : ℝ) (x y : E) : ‖φ t s x - φ t s y‖ ≤ Real.exp (K * |t - s|) * ‖x - y‖ := by
  sorry

end CoulombCutoff
