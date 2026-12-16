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
  have := timedep_dist_le (F := fun _ => F) (K := K) (fun _ => hF) (f := fun r => Φ r x)
    (g := fun r => Φ r y) (fun r => hΦ.deriv x r) (fun r => hΦ.deriv y r) 0 t
  simpa [hΦ.zero, dist_eq_norm, mul_comm] using this

/-- A.I1.4: joint continuity of `(t, x) ↦ Φ t x`. -/
theorem continuous_flow {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) : Continuous (Function.uncurry Φ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have hct : ∀ x, Continuous fun t => Φ t x := fun x =>
    continuous_iff_continuousAt.2 fun t => (hΦ.deriv x t).continuousAt
  have hz : Filter.Tendsto (fun p : ℝ × E => Real.exp (K * |p.1|) * dist p.2 x₀ +
      dist (Φ p.1 x₀) (Φ t₀ x₀)) (nhds (t₀, x₀)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun p : ℝ × E => dist p.2 x₀) (nhds (t₀, x₀)) (nhds 0) := by
      have : Filter.Tendsto (fun p : ℝ × E => p.2) (nhds (t₀, x₀)) (nhds x₀) :=
        continuousAt_snd
      simpa using this.dist (tendsto_const_nhds (x := x₀))
    have h2 : Filter.Tendsto (fun p : ℝ × E => dist (Φ p.1 x₀) (Φ t₀ x₀)) (nhds (t₀, x₀))
        (nhds 0) := by
      have : Filter.Tendsto (fun p : ℝ × E => Φ p.1 x₀) (nhds (t₀, x₀)) (nhds (Φ t₀ x₀)) :=
        ((hct x₀).tendsto t₀).comp continuousAt_fst
      simpa using this.dist (tendsto_const_nhds (x := Φ t₀ x₀))
    have h3 : Continuous fun p : ℝ × E => Real.exp (K * |p.1|) := by fun_prop
    simpa using (h3.continuousAt.tendsto.mul h1).add h2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hz)
  obtain ⟨t, x⟩ := p
  have h1 := flow_lipschitz_in_initial hF hΦ t x x₀
  rw [← dist_eq_norm, ← dist_eq_norm] at h1
  have h2 := dist_triangle (Φ t x) (Φ t x₀) (Φ t₀ x₀)
  simp only [Function.uncurry_apply_pair]
  linarith

/-- A.I1.4 (time-dependent; serves R4.4.1, R4.4.3, A.S4.3):
`‖φ t s x - φ t s y‖ ≤ e^{K|t-s|} ‖x - y‖`. -/
theorem timedepFlow_lipschitz_in_initial {K : NNReal} {F : ℝ → E → E}
    (hF : ∀ t, LipschitzWith K (F t)) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (t s : ℝ) (x y : E) : ‖φ t s x - φ t s y‖ ≤ Real.exp (K * |t - s|) * ‖x - y‖ := by
  have := timedep_dist_le hF (f := fun r => φ r s x) (g := fun r => φ r s y)
    (fun r => hφ.deriv s x r) (fun r => hφ.deriv s y r) s t
  simpa [hφ.self, dist_eq_norm, mul_comm] using this

end CoulombCutoff
