module

public import CoulombCutoff.Infra.Flow.Group
public import CoulombCutoff.Setting.VlasovPoisson

/-!
# Time-dependent flows (evolution families)

Infrastructure I1, node A.I1.3 (PLAN §3). Realises the characteristics `φ_{t,s}` of the Vlasov
field `(x, v) ↦ (v, E_t(x))` used in rev4 §2 (eq:bounds sketch, L279-295) and R4.4.1, R4.4.3.
Lean form: `IsTimeDepFlow F φ` with `φ t s x` the position at time `t` of the solution of
`ẏ = F(r, y)` passing through `x` at time `s`; the Vlasov field is `vlasovField G`.
`IsTimeDepFlow (vlasovField (selfField ω f)) φ` is exactly `IsVlasovCharacteristic ω f φ`.

Main declarations: `IsTimeDepFlow`, `vlasovField`, `exists_flow_of_lipschitz_timedep`,
`timedepFlow_comp`, `timedepFlow_unique`, `isVlasovCharacteristic_iff`, `lipschitzWith_vlasovField`.
-/

@[expose] public section

namespace CoulombCutoff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `φ t s x` is the value at time `t` of the solution of `ẏ = F(r, y)` with `y(s) = x`
(A.I1.3). -/
structure IsTimeDepFlow (F : ℝ → E → E) (φ : ℝ → ℝ → E → E) : Prop where
  /-- `φ_{t,t} = id`. -/
  self : ∀ t x, φ t t x = x
  /-- The ODE in the first time variable. -/
  deriv : ∀ t x s, HasDerivAt (fun r => φ r t x) (F s (φ s t x)) s

/-- A.I1.3 (I1, time-dependent; serves A.I4.1, R4.4.1): a field jointly continuous in `(t, x)`
and uniformly Lipschitz in `x` has a global two-parameter flow. -/
theorem exists_flow_of_lipschitz_timedep [FiniteDimensional ℝ E] {K : NNReal} {F : ℝ → E → E}
    (hcont : Continuous (Function.uncurry F)) (hF : ∀ t, LipschitzWith K (F t)) :
    ∃ φ : ℝ → ℝ → E → E, IsTimeDepFlow F φ := by
  sorry

/-- A.I1.3: the evolution property `φ_{r,t} = φ_{r,s} ∘ φ_{s,t}`. -/
theorem timedepFlow_comp {K : NNReal} {F : ℝ → E → E} (hcont : Continuous (Function.uncurry F))
    (hF : ∀ t, LipschitzWith K (F t)) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (r s t : ℝ) (x : E) : φ r t x = φ r s (φ s t x) := by
  sorry

/-- A.I1.3 (uniqueness): two two-parameter flows of the same field agree. -/
theorem timedepFlow_unique {K : NNReal} {F : ℝ → E → E} (hF : ∀ t, LipschitzWith K (F t))
    {φ ψ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (hψ : IsTimeDepFlow F ψ) : φ = ψ := by
  sorry

end General

/-- The Vlasov field `(x, v) ↦ (v, G(t, x))` on `Phase` (R4.1.4 characteristics; A.I1.3). -/
def vlasovField (G : ℝ → Pos → Pos) (t : ℝ) (z : Phase) : Phase := (z.2, G t z.1)

/-- A.I1.3 / A.Set.19: `IsVlasovCharacteristic ω f φ` is `IsTimeDepFlow` of
`vlasovField (selfField ω f)`. -/
theorem isVlasovCharacteristic_iff (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) :
    IsVlasovCharacteristic ω f φ ↔ IsTimeDepFlow (vlasovField (selfField ω f)) φ := by
  sorry

/-- A.I1.3: if `G t` is `K`-Lipschitz then `vlasovField G t` is `max 1 K`-Lipschitz for the
product (max) norm of `Phase` (the field is `(v, G)`; used by A.I1.4, A.I2.3, A.I4.1). -/
theorem lipschitzWith_vlasovField {K : NNReal} {G : ℝ → Pos → Pos}
    (hG : ∀ t, LipschitzWith K (G t)) (t : ℝ) : LipschitzWith (max 1 K) (vlasovField G t) := by
  sorry

end CoulombCutoff
