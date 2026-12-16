module

public import CoulombCutoff.Infra.Flow.Variation
public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `eq:bounds` (A.I4.5): abstract flow tools

Part of the decomposition of A.I4.3--A.I4.7 (route in `harness/notes/A.I4.md`, statement layer
`Infra/VP/Bounds.lean`). ODE facts for a time-dependent field `F : ℝ → E → E` on a
finite-dimensional space, with no regularity in time beyond continuity (the self field of a
classical solution is not assumed `C¹` in `t`, so `flow_hasFDerivAt_variation` of
`Infra/Flow/Variation.lean` does not apply as stated).

Main declarations: `osgood_rpow_bound` (log-Lipschitz comparison), the variation equation
`flow_hasFDerivAt_variation_of_continuous`, `flow_fderiv_continuous_bound`, `flow_fderiv_holder`,
`flow_contDiff_two`.
-/

@[expose] public section

namespace CoulombCutoff

open Set

/-- Osgood comparison for a log-Lipschitz modulus (M-H, ~150 lines; rev4 L285 "the usual modulus
`C r (1 + |log r|)` gives Hölder continuity of the flow and its inverse by integration").
If `δ > 0` and `|δ'| ≤ C δ (1 + |log δ|)` on `[a, b]`, `b - a ≤ T'`, then
`δ t ≤ K δ s ^ α` whenever `δ s ≤ 1`, for `s, t ∈ [a, b]` (both time directions).
Hint: `Λ(δ) = -log (1 + log (1 + 1/δ))` is increasing with `Λ'(δ) = 1/(δ (1+δ) (1 + log(1+1/δ)))`,
and `Λ'(δ) |δ'| ≤ C` for all `δ > 0` (`δ ≤ 1`: `1 + log(1+1/δ) ≥ 1 + |log δ|`; `δ ≥ 1`:
`(1 + log δ)/(1 + δ) ≤ 1`). Hence `|Λ(δ t) - Λ(δ s)| ≤ C T'`
(`norm_image_sub_le_of_norm_deriv_le_segment'`). Take `α = e^{-C T'}/2`; inverting `Λ` gives
`δ t ≤ 2e δ s^α` if `δ s ≤ δ⋆ := (2e)^{-1/α}`. If `δ⋆ < δ s ≤ 1`, use
`|(log δ)'| ≤ C (1 + |log δ|)`, so `1 + |log δ t| ≤ (1 + |log δ⋆|) e^{C T'}`, a bound `M⋆` on
`δ t`, and `δ t ≤ (M⋆/δ⋆^α) δ s^α`. -/
theorem osgood_rpow_bound {C T' : ℝ} (hC : 0 ≤ C) (hT' : 0 ≤ T') :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ ∀ (δ δ' : ℝ → ℝ) (a b : ℝ), b - a ≤ T' →
      (∀ r ∈ Icc a b, HasDerivAt δ (δ' r) r) → (∀ r ∈ Icc a b, 0 < δ r) →
      (∀ r ∈ Icc a b, |δ' r| ≤ C * δ r * (1 + |Real.log (δ r)|)) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, δ s ≤ 1 → δ t ≤ K * δ s ^ α := by
  sorry

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The variation equation for a field that is only continuous in time (L-M, ~130 lines).
Same conclusion as `flow_hasFDerivAt_variation` (`Infra/Flow/Variation.lean`), with the joint
`C¹` hypothesis replaced by: `F` jointly continuous, `F t` differentiable, `∇ₓF` jointly
continuous. Hint: copy the proof of `flow_hasFDerivAt_variation` and of its helpers
`exists_uniform_taylor`, `lipschitz_of_fderiv_bound`, `hasFDerivAt_of_variation`: they only use
`continuous_fderiv_field hF1` (replace by `hDF`) and `contDiff_slice hF1 t` (replace by `hFd t`). -/
theorem flow_hasFDerivAt_variation_of_continuous {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) :
    ∃ D : ℝ → E →L[ℝ] E, D s = ContinuousLinearMap.id ℝ E ∧
      (∀ r, HasDerivAt D ((fderiv ℝ (F r) (φ r s x)).comp (D r)) r) ∧
      ∀ r, HasFDerivAt (φ r s) (D r) x := by
  sorry

/-- `C¹` dependence on the initial point with the Gronwall bound (M, ~80 lines):
`φ r s` is differentiable, `x ↦ ∇φ_{r,s}(x)` is continuous and `‖∇φ_{r,s}‖ ≤ e^{K|r-s|}`.
Hint: `flow_hasFDerivAt_variation_of_continuous`; the bound by `norm_le_gronwall_two_sided`
(`Infra/Flow/Variation.lean`, `ε = 0`) on `D`, `D s = id`; continuity in `x` by Gronwall on
`D_x - D_{x'}`: `(D_x - D_{x'})' = A_x (D_x - D_{x'}) + (A_x - A_{x'}) D_{x'}` with
`A_x(r) = ∇F(r, φ r s x)`, and `A_{x'} → A_x` uniformly on `[s, r]` (uniform continuity of `hDF`
on a compact neighbourhood of the curve, `timedepFlow_lipschitz_in_initial`). -/
theorem flow_fderiv_continuous_bound {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (r s : ℝ) :
    Differentiable ℝ (φ r s) ∧ Continuous (fderiv ℝ (φ r s)) ∧
      ∀ x, ‖fderiv ℝ (φ r s) x‖ ≤ Real.exp (K * |r - s|) := by
  sorry

/-- Hölder continuity of the flow derivative (M, ~100 lines; rev4 L291 "the variation equation
gives uniform `C^α` bounds on the flow derivatives"). If `∇F(τ, ·)` is `β`-Hölder and `φ_{τ,s}`
is `α`-Hölder (scale `≤ 1`) for `τ ∈ [a, b]`, then `∇φ_{r,s}` is `αβ`-Hölder.
Hint: `w = D_x - D_{x'}` (`flow_hasFDerivAt_variation_of_continuous`) satisfies
`‖w'‖ ≤ K ‖w‖ + Λ Cφ^β ‖x - x'‖^{αβ} e^{K|τ - s|}` (`Real.mul_rpow`, `Real.rpow_mul`),
`w s = 0`; `norm_le_gronwall_two_sided` and `gronwallBound 0 K ε x ≤ ε x e^{Kx}`. -/
theorem flow_fderiv_holder {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    {a b Λ β Cφ α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hCφ : 0 ≤ Cφ)
    (hH : ∀ τ ∈ Icc a b, ∀ y y', ‖fderiv ℝ (F τ) y - fderiv ℝ (F τ) y'‖ ≤ Λ * ‖y - y'‖ ^ β)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hφH : ∀ τ ∈ Icc a b, ∀ x x', ‖x - x'‖ ≤ 1 → ‖φ τ s x - φ τ s x'‖ ≤ Cφ * ‖x - x'‖ ^ α) :
    ∀ r ∈ Icc a b, ∀ x x', ‖x - x'‖ ≤ 1 →
      ‖fderiv ℝ (φ r s) x - fderiv ℝ (φ r s) x'‖ ≤
        Λ * Cφ ^ β * |r - s| * Real.exp (2 * K * |r - s|) * ‖x - x'‖ ^ (α * β) := by
  sorry

/-- `C²` dependence on the initial point (H, ~250 lines; rev4 L294 "bounds `∇²E_t`, hence the
second derivatives of the flow"), for a field `C²` in space with `∇F`, `∇²F` jointly continuous
and bounded. Bounds: `‖∇φ_{r,s}‖ ≤ e^{K|r-s|}`, `‖∇²φ_{r,s}‖ ≤ K₂ |r-s| e^{3K|r-s|}`.
Hint (augmented system): on `E × (E →L[ℝ] E)` the field
`G(τ, (y, J)) = (F τ y, ∇F(τ, y) ∘ χ(J))`, `χ(J) = κ(J) • J` with `κ` a `ContDiffBump` at `0`
of radius `> e^{K|r-s|}` (keeps `G` globally Lipschitz), satisfies the hypotheses of
`flow_fderiv_continuous_bound`; its flow through `(x, id)` is `(φ r s x, ∇φ_{r,s} x)` (uniqueness,
the cut-off is inactive by the Gronwall bound), so `x ↦ ∇φ_{r,s} x` is `C¹`; conclude with
`contDiff_succ_iff_fderiv`. The bound: `L = ∇²φ` solves `L' = ∇²F[J·, J·] + ∇F ∘ L`, `L(s) = 0`.
Norms: `‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖` (`norm_iteratedFDeriv_fderiv`,
`norm_iteratedFDeriv_one`). Alternative: Gronwall directly on
`∇φ(x+h) - ∇φ(x) - L h`, as in `hasFDerivAt_of_variation`. -/
theorem flow_contDiff_two {K K₂ : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hF2 : ∀ t, ContDiff ℝ 2 (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hD2F : Continuous fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) (hK₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (F t)) x‖ ≤ K₂)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (r s : ℝ) :
    ContDiff ℝ 2 (φ r s) ∧ ∀ x, ‖fderiv ℝ (φ r s) x‖ ≤ Real.exp (K * |r - s|) ∧
      ‖iteratedFDeriv ℝ 2 (φ r s) x‖ ≤ K₂ * |r - s| * Real.exp (3 * K * |r - s|) := by
  sorry

end General

end CoulombCutoff
