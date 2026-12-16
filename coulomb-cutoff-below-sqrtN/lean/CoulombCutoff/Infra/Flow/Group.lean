module

public import CoulombCutoff.Infra.Flow.Existence
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Group property of Lipschitz flows

Infrastructure I1, node A.I1.2 (PLAN §3). Serves the definition of `F_N` (R4.2.2:
`F_N(t, Z) = ∏ f_in((Φ_{-t} Z)_i)` is constant along the flow), Liouville (A.I2.4) and A.S2.2.
Lean form: for a globally Lipschitz field, any two flows coincide (uniqueness), hence
`Φ (s + t) = Φ s ∘ Φ t`, `Φ t` is bijective with inverse `Φ (-t)`.

Main declarations: `flow_unique`, `flow_zero`, `flow_add`, `flow_neg_comp`, `flow_bijective`.
-/

@[expose] public section

namespace CoulombCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A.I1.2 (I1, uniqueness): two flows of a globally Lipschitz field agree. -/
theorem flow_unique {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ Ψ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (hΨ : IsFlow F Ψ) : Φ = Ψ := by
  sorry

/-- A.I1.2: `Φ 0 = id`. -/
theorem flow_zero {F : E → E} {Φ : ℝ → E → E} (hΦ : IsFlow F Φ) : Φ 0 = id := by
  sorry

/-- A.I1.2 (I1, group property): `Φ (s + t) x = Φ s (Φ t x)`. -/
theorem flow_add {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (s t : ℝ) (x : E) : Φ (s + t) x = Φ s (Φ t x) := by
  sorry

/-- A.I1.2: `Φ (-t) (Φ t x) = x` (used for `F_N` constant along the flow, R4.2.2). -/
theorem flow_neg_comp {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (t : ℝ) (x : E) : Φ (-t) (Φ t x) = x := by
  sorry

/-- A.I1.2: each time-`t` map is a bijection of `E`. -/
theorem flow_bijective {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (t : ℝ) : Function.Bijective (Φ t) := by
  sorry

end CoulombCutoff
