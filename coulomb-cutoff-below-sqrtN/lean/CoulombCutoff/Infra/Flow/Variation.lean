module

public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.Flow.Osgood
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Differentiability of the flow and the variation equation

Infrastructure I1, node A.I1.5 (PLAN §3). Realises the variation equation used in rev4 L279-295
("The variation equation now gives uniform `C^α` bounds on the flow derivatives") and R4.4.3,
R4.4.17a (`∂_v x_s = s (Id + O(s²))`, the free-streaming expansion of the Vlasov flow).
Lean form: for a jointly `C¹` field with `‖∇_x F‖ ≤ K`, `x ↦ φ t s x` is differentiable and
`D(r) = ∇φ_{r,s}(x)` solves `Ḋ = (∇F)(r, φ_{r,s}x) D`, `D(s) = Id`. For the Vlasov field
`(v, G(t,x))` with `‖∇G‖ ≤ L`: `‖∂_v x_{t₀+s} - s Id‖ ≤ L |s|³` whenever `L s² ≤ 1`
(constant derived by Gronwall-type bootstrap; both Picard iterates stay within `4/3` of free
streaming).

Main declarations: `flow_differentiableAt`, `flow_fderiv_self`, `flow_fderiv_hasDerivAt`,
`dvFlow_approx`.
-/

@[expose] public section

namespace CoulombCutoff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A.I1.5 (E4): the two-parameter flow of a jointly `C¹` field with bounded spatial derivative
is differentiable in the initial point. -/
theorem flow_differentiableAt {K : NNReal} {F : ℝ → E → E}
    (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (t s : ℝ) (x : E) :
    DifferentiableAt ℝ (φ t s) x := by
  sorry

/-- A.I1.5: `∇φ_{s,s}(x) = Id`. -/
theorem flow_fderiv_self {F : ℝ → E → E} {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) : fderiv ℝ (φ s s) x = ContinuousLinearMap.id ℝ E := by
  sorry

/-- A.I1.5 (variation equation): `d/dr ∇φ_{r,s}(x) = (∇F)(r, φ_{r,s} x) ∘ ∇φ_{r,s}(x)`. -/
theorem flow_fderiv_hasDerivAt {K : NNReal} {F : ℝ → E → E}
    (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) (x : E) (r : ℝ) :
    HasDerivAt (fun r' => fderiv ℝ (φ r' s) x)
      ((fderiv ℝ (F r) (φ r s x)).comp (fderiv ℝ (φ r s) x)) r := by
  sorry

end General

/-- A.I1.5 (R4.4.3, R4.4.17a): for the Vlasov flow of `(v, G(t, x))` with `G` jointly `C¹` and
`‖∇_x G‖ ≤ L`, the derivative of the position at time `t₀ + s` with respect to the initial
velocity at time `t₀` is `s Id` up to `L |s|³`, provided `L s² ≤ 1`. -/
theorem dvFlow_approx {L : ℝ} {G : ℝ → Pos → Pos}
    (hG1 : ContDiff ℝ 1 (fun p : ℝ × Pos => G p.1 p.2)) (hL : ∀ t x, ‖fderiv ℝ (G t) x‖ ≤ L)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsTimeDepFlow (vlasovField G) φ) (t₀ s : ℝ)
    (hs : L * s ^ 2 ≤ 1) (z : Phase) :
    ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
        ((fderiv ℝ (φ (t₀ + s) t₀) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))
      - s • ContinuousLinearMap.id ℝ Pos‖ ≤ L * |s| ^ 3 := by
  sorry

end CoulombCutoff
