module

public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Flows: dependence on the initial time, and on the field

Auxiliary to infrastructure I5 (A.I5.2, local existence; route in `harness/notes/A.I5.md`), not a
numbered paper item. For a field `F` jointly continuous, `C¹` in `x` with `∇ₓF` jointly continuous
and bounded, the flow `φ s t x` (position at time `s` of the solution through `x` at time `t`) is
`C¹` in `(t, x)` jointly, with `∂ₜ φ s t x = -∇φ_{s,t}(x) F(t, x)`: this makes
`f(t, z) = f_in(φ_{0,t} z)` a classical (`C¹`) solution of the transport equation. Also the
Gronwall bound for the difference of the flows of two fields.

Main declarations: `continuous_fderiv_timedepFlow_final`, `continuous_fderiv_timedepFlow_initial`,
`hasDerivAt_timedepFlow_initial`, `hasFDerivAt_timedepFlow_initial`, `timedepFlow_sub_le`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Joint continuity of `(τ, x) ↦ ∇φ_{τ,s}(x)` (final time varying; F1, M, ~60 lines). Hint:
`flow_fderiv_uniform_continuous` (FlowTools) gives continuity in `x` uniformly for `τ` in a
compact interval; continuity in `τ` for fixed `x` from `flow_fderiv_hasDerivAt_of_continuous`;
split `‖D(τ', x') - D(τ, x)‖ ≤ ‖D(τ', x') - D(τ', x)‖ + ‖D(τ', x) - D(τ, x)‖`. -/
theorem continuous_fderiv_timedepFlow_final {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) :
    Continuous fun p : ℝ × E => fderiv ℝ (φ p.1 s) p.2 := by
  sorry

/-- Joint continuity of `(t, x) ↦ ∇φ_{s,t}(x)` (initial time varying; F1', M, ~60 lines).
Hint: the group law `φ t s (φ s t x) = x` (`timedepFlow_comp`, Lipschitz from
`lipschitzWith_of_fderiv_bound_of_differentiable`) and the chain rule give
`∇φ_{t,s}(φ s t x) ∘ ∇φ_{s,t}(x) = id` and the reverse, so
`∇φ_{s,t}(x) = Ring.inverse (∇φ_{t,s}(φ s t x))`; the argument is continuous in `(t, x)`
(`continuous_fderiv_timedepFlow_final`, `IsTimeDepFlow.continuous_joint`) and a unit, and
`NormedRing.inverse_continuousAt`. -/
theorem continuous_fderiv_timedepFlow_initial {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) :
    Continuous fun p : ℝ × E => fderiv ℝ (φ s p.1) p.2 := by
  sorry

/-- Derivative in the initial time (F2, M, ~60 lines): `∂ₜ φ s t x = -∇φ_{s,t}(x) F(t, x)`.
Hint: for fixed `t`, `φ s r x = φ s t (φ t r x)` (group law); `r ↦ φ t r x` has derivative
`-F(t, x)` at `r = t` (integral form `φ t r x - x = ∫_r^t F(σ, φ σ r x) dσ`, continuity of
`(σ, r) ↦ F(σ, φ σ r x)` at `(t, t)`, or `HasDerivAt` of the inverse relation); chain rule
`HasFDerivAt.comp_hasDerivAt` with `φ s t` differentiable at `x`
(`flow_fderiv_continuous_bound`). -/
theorem hasDerivAt_timedepFlow_initial {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s t : ℝ) (x : E) :
    HasDerivAt (fun r => φ s r x) (-(fderiv ℝ (φ s t) x) (F t x)) t := by
  sorry

/-- Joint `C¹` of `(t, x) ↦ φ s t x` (F3, M, ~60 lines), with its derivative.
Hint: `hasStrictFDerivAt_uncurry_coprod` (Mathlib, `FDeriv/Partial`) with the partial derivatives
of `hasDerivAt_timedepFlow_initial` (as `smulRight`) and `flow_fderiv_continuous_bound`, both
continuous (`continuous_fderiv_timedepFlow_initial`, `hFc`, `IsTimeDepFlow.continuous_joint`);
`ContDiff ℝ 1` from `contDiff_one_iff_fderiv` (derivative continuous). -/
theorem hasFDerivAt_timedepFlow_initial {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × E => φ s p.1 p.2) ∧ ∀ (t : ℝ) (x : E),
      HasFDerivAt (fun p : ℝ × E => φ s p.1 p.2)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (-(fderiv ℝ (φ s t) x) (F t x))).coprod
          (fderiv ℝ (φ s t) x)) (t, x) := by
  sorry

/-- Gronwall bound for the flows of two fields (P8, M, ~70 lines): if `F₁` is `K`-Lipschitz in `x`
and `‖F₁ r y - F₂ r y‖ ≤ e r` between `t` and `s`, then
`‖φ₁ s t z - φ₂ s t z‖ ≤ e^{K|s-t|} |∫_t^s e|`. Hint: `w r = φ₁ r t z - φ₂ r t z`, `w t = 0`,
`‖w'‖ ≤ K ‖w‖ + e r`; Gronwall in integral form (`norm_le_gronwall_two_sided` of
`Infra/Flow/Variation.lean` with `ε = sup e` gives a weaker bound; for the integral form use
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` with the comparison function
`B r = e^{K|r - t|} ∫_t^r e`). -/
theorem timedepFlow_sub_le {K : NNReal} {F₁ F₂ : ℝ → E → E} (hF₁ : ∀ t, LipschitzWith K (F₁ t))
    {φ₁ φ₂ : ℝ → ℝ → E → E} (h₁ : IsTimeDepFlow F₁ φ₁) (h₂ : IsTimeDepFlow F₂ φ₂)
    {e : ℝ → ℝ} (he : Continuous e) {s t : ℝ}
    (hd : ∀ r ∈ uIcc s t, ∀ y, ‖F₁ r y - F₂ r y‖ ≤ e r) (z : E) :
    ‖φ₁ s t z - φ₂ s t z‖ ≤ Real.exp (K * |s - t|) * |∫ r in t..s, e r| := by
  sorry

end General

end CoulombCutoff
