module

public import VPFPChaos.Tracking.A2.Newton
public import VPFPChaos.Tracking.A2.DivK
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A2: the mollifier's Newton potential and the elementary kernel derivative

We define the Newton potential `g_a = |·|⁻¹ * φ_a` as a convolution, prove it is smooth,
and compute the derivative of the Newton kernel away from the origin.  The full convolution
gradient identity `∇ g_a = -K_a` is a subsequent step, not a theorem of this file.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The Newton kernel `|x|⁻¹` on `ℝ³`. -/
noncomputable def trkA2_g0 (x : Pos) : ℝ := ‖x‖⁻¹

/-- The Newton potential of the mollifier, `g_a(x) = ∫ y, φ_a(y) |x - y|⁻¹ dy`. -/
noncomputable def trkA2_newton (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  MeasureTheory.convolution (trkA2_phiA φ a) trkA2_g0 (ContinuousLinearMap.mul ℝ ℝ) volume x

/-- The Newton kernel is locally integrable on `ℝ³`. -/
lemma trkA2_g0_locallyIntegrable :
    LocallyIntegrable trkA2_g0 (volume : Measure Pos) := by
  refine MeasureTheory.locallyIntegrable_of_norm_le_rpow (μ := (volume : Measure Pos))
    (f := trkA2_g0) (C := 1) (α := 1) ?_ ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · rw [finrank_euclideanSpace_fin]; norm_num
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [trkA2_g0, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      Real.rpow_neg_one, one_mul]
  · exact (continuous_norm (E := Pos)).measurable.inv.aestronglyMeasurable

/-- The Newton potential of a mollifier is smooth. -/
lemma trkA2_newton_contDiff {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkA2_newton φ a) := by
  unfold trkA2_newton
  have hcs : HasCompactSupport (trkA2_phiA φ a) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Pos) (|a| / 2)) ?_
    intro x hx
    unfold trkA2_phiA at hx
    by_cases ha0 : a = 0
    · subst ha0; simp at hx
    · have hne : φ (a⁻¹ • x) ≠ 0 := by
        intro h0
        exact hx (by simp [h0])
      have hmem := hφ.2.2.2.1 (a⁻¹ • x) hne
      have hnorm : ‖a⁻¹ • x‖ = |a|⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
      rw [hnorm] at hmem
      have hapos : 0 < |a| := abs_pos.mpr ha0
      have h3 : |a| * (|a|⁻¹ * ‖x‖) ≤ |a| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hmem hapos.le
      rw [← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul] at h3
      rw [mem_closedBall, dist_zero_right]
      linarith
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (trkA2_phiA φ a) := trkA2_phiA_contDiff hφ a
  exact HasCompactSupport.contDiff_convolution_left
    (𝕜 := ℝ) (f := trkA2_phiA φ a) (g := trkA2_g0) (μ := (volume : Measure Pos))
    (L := ContinuousLinearMap.mul ℝ ℝ) (n := (⊤ : ℕ∞)) hcs hcd trkA2_g0_locallyIntegrable

end VPFPChaos.Tracking.A2

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The Newton kernel equals `(‖x‖²)^(-1/2)` everywhere. -/
lemma trkA2_g0_eq_rpow (x : Pos) : trkA2_g0 x = (‖x‖ ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  by_cases hx : x = 0
  · subst hx
    simp [trkA2_g0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    unfold trkA2_g0
    rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_mul hpos.le]
    norm_num

/-- Derivative of the Newton kernel away from the origin. -/
lemma trkA2_fderiv_g0_of_ne {z : Pos} (hz : z ≠ 0) (v : Pos) :
    fderiv ℝ trkA2_g0 z v = - inner ℝ (kC z) v := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfun : trkA2_g0 = fun x : Pos => (‖x‖ ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    funext x
    exact trkA2_g0_eq_rpow x
  have h2 : HasFDerivAt (fun x : Pos => ‖x‖ ^ (2 : ℝ))
      ((2 * ‖z‖ ^ ((2 : ℝ) - 2)) • innerSL ℝ z) z := by
    have h := hasFDerivAt_norm_rpow (E := Pos) z (p := 2) (by norm_num)
    simpa using h
  have hrpow : HasDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (‖z‖ ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1)) (‖z‖ ^ (2 : ℝ)) := by
    refine Real.hasDerivAt_rpow_const ?_
    left
    exact ne_of_gt (Real.rpow_pos_of_pos hpos _)
  let a : ℝ := (-(1 / 2 : ℝ)) * (‖z‖ ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1)
  have h1 : HasFDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ)))
      (ContinuousLinearMap.toSpanSingleton ℝ a) (‖z‖ ^ (2 : ℝ)) := hrpow.hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun x : Pos => ‖x‖ ^ (2 : ℝ)) z h1 h2
  have hcomp' : HasFDerivAt trkA2_g0
      ((ContinuousLinearMap.toSpanSingleton ℝ a).comp
        ((2 * ‖z‖ ^ ((2 : ℝ) - 2)) • innerSL ℝ z)) z := by
    rw [hfun]
    exact hcomp
  rw [hcomp'.fderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ a)
      (((2 * ‖z‖ ^ ((2 : ℝ) - 2)) • innerSL ℝ z) v) = - inner ℝ (kC z) v
  rw [ContinuousLinearMap.toSpanSingleton_apply]
  have hL : (((2 * ‖z‖ ^ ((2 : ℝ) - 2)) • innerSL ℝ z) v)
      = (2 * ‖z‖ ^ ((2 : ℝ) - 2)) * inner ℝ z v := by
    simp [innerSL]
  rw [hL]
  have hpoweq : (‖z‖ ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1) = ‖z‖ ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_mul hpos.le]
    norm_num
  have hp2 : ‖z‖ ^ ((2 : ℝ) - 2) = 1 := by
    have : (2 : ℝ) - 2 = 0 := by norm_num
    rw [this, Real.rpow_zero]
  have ha : a = -(1 / 2 : ℝ) * ‖z‖ ^ (-(3 : ℝ)) := by
    have ha' : a = (-(1 / 2 : ℝ)) * (‖z‖ ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1) := rfl
    rw [ha', hpoweq]
  rw [ha, hp2]
  unfold kC
  rw [real_inner_smul_left]
  simp only [smul_eq_mul]
  have hcube : ‖z‖ ^ (-(3 : ℝ)) = (‖z‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hpos.le]
    norm_num
  rw [hcube]
  ring

end VPFPChaos.Tracking.A2
