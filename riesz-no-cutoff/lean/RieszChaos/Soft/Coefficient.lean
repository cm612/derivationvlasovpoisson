module

public import RieszChaos.Soft.Setup
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.SoftBetaContinuity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Landau coefficient `I_s`, `β(t)` and `κ` of Theorem 19 (B19)

This module formalises the coefficient of TeX 3000–3018 of
`Coulomb-subcritical-rev1.tex`:

* `softPerpProjection (v - w)` is the orthogonal projection
  `Π_{(v-w)^⊥}` onto the velocity hyperplane orthogonal to `v - w`
  (total at `v = w`, where `v - w = 0` and the projection is the identity,
  i.e. the orthogonal projection onto `0^⊥ = ℝ³`);
* `landauIntegrand f s x v w` is
  `f_s(x,v) f_s(x,w) |Π_{(v-w)^⊥}(ψ_s(x,v) - ψ_s(x,w))|² / |v-w|`, with
  `ψ_s = velocityScore f s = ∇_v log f_s`, total at `v = w` by Lean's
  division convention;
* `landauCoefficient f s = I_s` is the integral over `x, v, w ∈ ℝ³`
  (TeX 3002–3007);
* `softBeta f t = π ∫_0^t I_s ds` and `softKappa f = π I_0`
  (TeX 3008–3009).

The positivity `I_s > 0` of TeX 3013–3018 and continuity of `β` are stated
as explicit OPEN analytic nodes with all hypotheses of the paper; they are
not hidden as fields.  All definitions are total and the immediate
nonnegativity and degenerate-time lemmas are proved below.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace RieszChaos

/-! ## Orthogonal projection onto `(v - w)^⊥` -/

/-- The orthogonal projection onto `w^⊥` in `ℝ³`, written without a case
split as `I - (‖w‖²)⁻¹ • (w ⊗ w)`.  At `w = 0` the second term is `0` by
Lean's inverse convention, so the result is the identity, which is the
orthogonal projection onto `0^⊥ = ℝ³`. -/
noncomputable def softPerpProjection (w : Pos) : Pos →L[ℝ] Pos :=
  (ContinuousLinearMap.id ℝ Pos) -
    ((‖w‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ w w)

lemma softPerpProjection_apply (w x : Pos) :
    softPerpProjection w x =
      x - ((‖w‖ ^ 2)⁻¹ * ⟪w, x⟫) • w := by
  simp [softPerpProjection, InnerProductSpace.rankOne_def, smul_smul, mul_comm]

/-- The projection is orthogonal to `w`; the formula also covers `w = 0`. -/
lemma inner_softPerpProjection_right (w x : Pos) :
    ⟪softPerpProjection w x, w⟫_ℝ = 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [softPerpProjection]
  · have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [softPerpProjection_apply, inner_sub_left, real_inner_smul_left]
    have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    rw [hww, real_inner_comm x w]
    field_simp
    ring

/-- The projection fixes vectors orthogonal to `w`. -/
lemma softPerpProjection_eq_self_of_inner_eq_zero {w x : Pos}
    (h : ⟪w, x⟫_ℝ = 0) : softPerpProjection w x = x := by
  rw [softPerpProjection_apply, h, mul_zero, zero_smul, sub_zero]

/-- For `w ≠ 0`, the projection annihilates `w`. -/
lemma softPerpProjection_apply_self {w : Pos} (hw : w ≠ 0) :
    softPerpProjection w w = 0 := by
  rw [softPerpProjection_apply]
  have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  rw [hww]
  have hpos : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  field_simp
  simp

/-! ## Landau integrand and coefficient `I_s` (TeX 3002–3009) -/

/-- The Landau-entropy-dissipation integrand of TeX 3002–3007 at fixed
spatial point `x` and velocities `v, w`:
`f_s(x,v) f_s(x,w) |Π_{(v-w)^⊥}(ψ_s(x,v) - ψ_s(x,w))|² / |v-w|`.
It is total in all arguments; at `v = w` the quotient is Lean's `0`. -/
noncomputable def landauIntegrand (f : ℝ → Phase → ℝ) (s : ℝ)
    (x v w : Pos) : ℝ :=
  f s (x, v) * f s (x, w) *
    ‖softPerpProjection (v - w)
      (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 /
    ‖v - w‖

lemma landauIntegrand_nonneg {f : ℝ → Phase → ℝ} {s : ℝ} {x v w : Pos}
    (hv : 0 ≤ f s (x, v)) (hw : 0 ≤ f s (x, w)) :
    0 ≤ landauIntegrand f s x v w := by
  unfold landauIntegrand
  have hnum : 0 ≤ f s (x, v) * f s (x, w) *
      ‖softPerpProjection (v - w)
        (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 := by
    positivity
  exact div_nonneg hnum (norm_nonneg _)

/-- The coefficient `I_s` of TeX 3002–3007:
`∫_{ℝ³} ∫_{ℝ³} ∫_{ℝ³} f_s(x,v) f_s(x,w)
 |Π_{(v-w)^⊥}(ψ_s(x,v) - ψ_s(x,w))|² / |v-w| dx dv dw`. -/
noncomputable def landauCoefficient (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  ∫ x : Pos, ∫ v : Pos, ∫ w : Pos, landauIntegrand f s x v w

/-- If `f_s ≥ 0` pointwise then `I_s ≥ 0`; no integrability is required for
the Bochner integral to be nonnegative. -/
lemma landauCoefficient_nonneg {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : ∀ x v : Pos, 0 ≤ f s (x, v)) : 0 ≤ landauCoefficient f s := by
  unfold landauCoefficient
  refine integral_nonneg fun x => ?_
  refine integral_nonneg fun v => ?_
  refine integral_nonneg fun w => ?_
  exact landauIntegrand_nonneg (hf x v) (hf x w)

/-- `β(t) := π ∫_0^t I_s ds` of TeX 3008.  This is the oriented interval
integral; for `t < 0` it is a total extension not used by the theorem. -/
noncomputable def softBeta (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  Real.pi * ∫ s in (0)..t, landauCoefficient f s

/-- `κ := π I_0` of TeX 3009. -/
noncomputable def softKappa (f : ℝ → Phase → ℝ) : ℝ :=
  Real.pi * landauCoefficient f 0

@[simp] lemma softBeta_zero (f : ℝ → Phase → ℝ) : softBeta f 0 = 0 := by
  simp [softBeta]

/-- Under the pointwise nonnegativity of all coefficients `I_s`, the
interval integral `β(t)` is nonnegative for `t ≥ 0`. -/
lemma softBeta_nonneg {f : ℝ → Phase → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ∀ s : ℝ, 0 ≤ landauCoefficient f s) :
    0 ≤ softBeta f t := by
  unfold softBeta
  exact mul_nonneg Real.pi_pos.le
    (intervalIntegral.integral_nonneg ht (fun s _ => hI s))

/-- Under a positive profile `f`, all integrands are nonnegative, hence
`I_s ≥ 0` for every `s`, and therefore `β(t) ≥ 0` for `t ≥ 0`. -/
lemma softBeta_nonneg_of_positive {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hpos : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, 0 < f t z)
    {t : ℝ} (ht : 0 ≤ t) (ht0 : t ≤ T0) :
    0 ≤ softBeta f t := by
  unfold softBeta
  refine mul_nonneg Real.pi_pos.le ?_
  exact intervalIntegral.integral_nonneg ht (fun s hs =>
    landauCoefficient_nonneg (fun x v => le_of_lt (hpos s ⟨hs.1, hs.2.trans ht0⟩ (x, v))))

/-- Under `SoftSetup`, `β` is nonnegative on `[0,T0]`. -/
lemma SoftSetup.softBeta_nonneg {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {t : ℝ} (ht : 0 ≤ t) (ht0 : t ≤ T0) :
    0 ≤ softBeta f t :=
  softBeta_nonneg_of_positive
    (fun s hs => RieszChaos.ProofsB.SoftProfileCoulombBounded.positive_at (t := s) h.limiting hs) ht ht0

/-- Under `SoftSetup`, `κ = π I_0 ≥ 0`. -/
lemma SoftSetup.softKappa_nonneg {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) : 0 ≤ softKappa f := by
  unfold softKappa
  refine mul_nonneg Real.pi_pos.le ?_
  exact landauCoefficient_nonneg
    (fun x v => le_of_lt (h.limiting.toSoftProfileCoulomb.positive (x, v)))

/-! ## Open analytic nodes of TeX 3008–3018 -/

/-- **OPEN analytic node (positivity of the Landau coefficient, TeX
3013–3018).**  Under the smooth positive limiting profile hypotheses of
TeX 2986–2991, `I_s > 0`: otherwise all score differences at a fixed
position would be parallel to velocity differences, forcing the velocity
derivative of the score to be scalar and constant in velocity, which
contradicts boundedness of the score or integrability of `f_s`.  The
proof uses mass conservation (from the classical Vlasov equation and the
initial unit mass) and dominated convergence for the integral; it is not
proved here. -/
theorem landauCoefficient_pos {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    0 < landauCoefficient f s := by
  sorry

/-- **Continuity of `β` (TeX 3008 and 3354–3400 interfaces).**
Under the smoothness and uniform rapid decay of TeX 2986–2991, `s ↦ I_s`
is continuous and dominated convergence gives continuity of
`t ↦ β(t) = π ∫_0^t I_s ds` on `[0,T0]`.  This identifies the
sample-continuous Gaussian paths of `SoftGaussianLimit`. -/
theorem continuousOn_softBeta {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ContinuousOn (softBeta f) (softTimeInterval T0) :=
  ProofsB.continuousOn_softBeta_closed hf

end RieszChaos
