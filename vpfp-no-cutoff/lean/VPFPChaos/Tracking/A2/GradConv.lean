module

public import VPFPChaos.Tracking.A2.Grad
public import VPFPChaos.Tracking.A1.PotentialGradient
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# A2: the convolution gradient identity `∇g_a = -K_a`

We identify the Newton potential `g_a = |·|⁻¹ * φ_a` of the mollifier with the
radial potential formula of block A1, differentiate it away from the origin, and
extend the resulting identity `∇g_a = -K_a` to the origin by parity.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The Newton potential as an explicit scalar integral. -/
lemma trkA2_newton_eq_integral {φ : Pos → ℝ} (a : ℝ) (x : Pos) :
    trkA2_newton φ a x =
      ∫ y : Pos, trkA2_phiA φ a y * ‖x - y‖⁻¹ := by
  unfold trkA2_newton trkA2_g0
  rw [MeasureTheory.convolution_mul]

/-- The rescaled mollifier is a radial probability density supported in the ball of
radius `a / 2`. -/
lemma trkA2_phiA_radialDensity {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    A1.trkA1_RadialDensity (trkA2_phiA φ a) (a / 2) where
  nonneg_R := by positivity
  continuous := (trkA2_phiA_contDiff hφ a).continuous
  nonneg := trkA2_phiA_nonneg hφ ha.le
  radial := by
    obtain ⟨f, hf⟩ := hφ.2.2.1
    refine ⟨fun r : ℝ => (a ^ 3)⁻¹ * f (a⁻¹ * r), fun x => ?_⟩
    unfold trkA2_phiA
    rw [hf (a⁻¹ • x), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  support := by
    intro x hx
    have hmem := trkA2_phiA_support_subset hφ ha (Function.mem_support.mpr hx)
    simpa [mem_closedBall, dist_zero_right] using hmem
  mass := trkA2_phiA_integral hφ ha

/-- The mollified field `trkA2_K` is the A1 convolution `K * φ_a`. -/
lemma trkA2_K_eq_convK {φ : Pos → ℝ} (a : ℝ) (x : Pos) :
    trkA2_K φ a x = trkA1_convK (trkA2_phiA φ a) x := by
  unfold trkA2_K trkA1_convK
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [trkA2_coulombKernel_one]

/-- Radial representation of `g_a` away from the origin. -/
lemma trkA2_newton_eq_potInt {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {x : Pos} (hx : x ≠ 0) :
    trkA2_newton φ a x =
      4 * Real.pi * A1.trkA1_potInt (trkA2_phiA φ a) (a / 2) ‖x‖ := by
  rw [trkA2_newton_eq_integral]
  exact A1.trkA1_potential_radial (trkA2_phiA_radialDensity hφ ha) hx

/-- Derivative of the radial potential `r ↦ 4π P(r)`. -/
lemma trkA2_potInt_hasDerivAt {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (fun u : ℝ =>
        4 * Real.pi * A1.trkA1_potInt (trkA2_phiA φ a) (a / 2) u)
      (-(A1.trkA1_theta (trkA2_phiA φ a) r) / r ^ 2) r := by
  have hρ : A1.trkA1_RadialDensity (trkA2_phiA φ a) (a / 2) :=
    trkA2_phiA_radialDensity hφ ha
  have hd := (A1.trkA1_potInt_hasDerivAt hρ hr).const_mul (4 * Real.pi)
  convert hd using 1
  unfold A1.trkA1_theta
  field_simp [hr.ne']

/-- `g_a` has Fréchet derivative `-(θ/r²) • innerSL (r⁻¹ x)` away from the origin. -/
lemma trkA2_newton_hasFDerivAt_of_ne {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (trkA2_newton φ a)
      ((-(A1.trkA1_theta (trkA2_phiA φ a) ‖x‖) / ‖x‖ ^ 2) •
        innerSL ℝ (‖x‖⁻¹ • x)) x := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hH := trkA2_potInt_hasDerivAt hφ ha hr
  have hnorm := A1.trkA1_hasFDerivAt_norm hx
  have hcomp := hH.comp_hasFDerivAt x hnorm
  have hev : (fun y : Pos => trkA2_newton φ a y) =ᶠ[nhds x]
      (fun y : Pos => 4 * Real.pi *
        A1.trkA1_potInt (trkA2_phiA φ a) (a / 2) ‖y‖) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show x ∈ {y : Pos | 0 < ‖y‖} from norm_pos_iff.mpr hx)] with y hy
    exact trkA2_newton_eq_potInt hφ ha (norm_pos_iff.mp hy)
  exact hcomp.congr_of_eventuallyEq hev

/-- The Newton potential is even. -/
lemma trkA2_newton_neg {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) (a : ℝ) (x : Pos) :
    trkA2_newton φ a (-x) = trkA2_newton φ a x := by
  unfold trkA2_newton
  refine MeasureTheory.convolution_neg_of_neg_eq (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure Pos)) ?_ ?_ (x := x)
  · refine Filter.Eventually.of_forall fun y => ?_
    obtain ⟨f, hf⟩ := hφ.2.2.1
    unfold trkA2_phiA
    rw [hf (a⁻¹ • (-y)), hf (a⁻¹ • y), norm_smul, norm_smul, norm_neg]
  · refine Filter.Eventually.of_forall fun y => ?_
    unfold trkA2_g0
    rw [norm_neg]

/-- The derivative at the origin of an even differentiable scalar function vanishes. -/
lemma trkA2_fderiv_zero_of_even {f : Pos → ℝ} (hf : DifferentiableAt ℝ f 0)
    (heven : ∀ x : Pos, f (-x) = f x) : fderiv ℝ f 0 = 0 := by
  set L : Pos →L[ℝ] ℝ := fderiv ℝ f 0
  have h1 : HasFDerivAt (fun x : Pos => f (-x))
      (L.comp (-(ContinuousLinearMap.id ℝ Pos))) 0 := by
    have hneg : HasFDerivAt (fun x : Pos => -x)
        (-(ContinuousLinearMap.id ℝ Pos)) 0 :=
      (-(ContinuousLinearMap.id ℝ Pos)).hasFDerivAt
    have hfL : HasFDerivAt f L 0 := by simpa [L] using hf.hasFDerivAt
    have hfL' : HasFDerivAt f L (-(0 : Pos)) := by simpa using hfL
    exact HasFDerivAt.comp (f := fun x : Pos => -x) (g := f) 0 hfL' hneg
  have h2 : HasFDerivAt (fun x : Pos => f (-x)) L 0 := by
    rw [show (fun x : Pos => f (-x)) = f from funext heven]
    exact hf.hasFDerivAt
  have huniq : L.comp (-(ContinuousLinearMap.id ℝ Pos)) = L := h1.unique h2
  ext v
  have hv : L (-v) = L v := by
    have := congrArg (fun M : Pos →L[ℝ] ℝ => M v) huniq
    simpa [ContinuousLinearMap.comp_apply] using this
  have hv' : - L v = L v := by simpa using hv
  have hsum : L v + L v = 0 := by
    have h := neg_add_cancel (L v)
    rwa [hv'] at h
  have htwo : (2 : ℝ) • L v = 0 := by
    simpa [two_smul] using hsum
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- The mollified field vanishes at the origin. -/
lemma trkA2_K_zero {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    trkA2_K φ a 0 = 0 := by
  have hρ := trkA2_phiA_radialDensity hφ ha
  rw [trkA2_K_eq_convK]
  exact A1.trkA1_convK_zero hρ.radial

/-- **Convolution gradient identity.** `∇g_a = -K_a` on all of `ℝ³`, as an identity of
continuous linear functionals `v ↦ ⟪K_a(x), v⟫`. -/
theorem trkA2_fderiv_newton {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    ∀ x : Pos, fderiv ℝ (trkA2_newton φ a) x = - innerSL ℝ (trkA2_K φ a x) := by
  intro x
  by_cases hx : x = 0
  · subst hx
    have heven : ∀ y : Pos, trkA2_newton φ a (-y) = trkA2_newton φ a y :=
      trkA2_newton_neg hφ a
    have hdiff : DifferentiableAt ℝ (trkA2_newton φ a) 0 :=
      ((trkA2_newton_contDiff hφ a).differentiable (by simp)) 0
    rw [trkA2_fderiv_zero_of_even hdiff heven, trkA2_K_zero hφ ha, map_zero, neg_zero]
  · have hρ := trkA2_phiA_radialDensity hφ ha
    let r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    let θ : ℝ := A1.trkA1_theta (trkA2_phiA φ a) r
    have hfd := trkA2_newton_hasFDerivAt_of_ne hφ ha hx
    have hK : trkA2_K φ a x = θ • kC x := by
      rw [trkA2_K_eq_convK]
      exact A1.trkA1_convK_radial_eq hρ hx
    apply ContinuousLinearMap.ext
    intro v
    rw [hfd.fderiv]
    rw [hK]
    have hL : ((-(θ) / r ^ 2) • innerSL ℝ (r⁻¹ • x)) v =
        (-(θ) / r ^ 2) * inner ℝ (r⁻¹ • x) v := rfl
    rw [hL]
    rw [inner_smul_left, RCLike.conj_to_real]
    have hkc : kC x = (r ^ 3)⁻¹ • x := by
      unfold kC
      rfl
    rw [hkc]
    change -θ / r ^ 2 * (r⁻¹ * inner ℝ x v) =
      - inner ℝ (θ • ((r ^ 3)⁻¹ • x)) v
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    field_simp [hr.ne']

end VPFPChaos.Tracking.A2
