module

public import RieszChaos.ProofsB.RieszFlowPotential
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Vector-valued Riesz convolution with the exponent-2 kernel

For a vector-valued density `H : Pos → Pos` (continuously differentiable
with bounded derivative and integrable), the convolution
`x ↦ ∫ y, ⟪H y, rieszKernel 2 (x - y)⟫ dy` is `C¹` with an explicit
derivative bound.  This is the analytic core needed to differentiate the
transposed pulled-back kernel action in `z`: after the change of variables
to physical Vlasov coordinates and the score identity
`f_t ψ_t = ∇_v f_t`, its `z`-dependence is exactly such a convolution.

The proof splits `rieszKernel 2 = rkNear 2 + rkFar 2` as in
`ProofsB/RieszFlowPotential.lean`: the near part is differentiated in the
density after a translation of variables (using `rkNear 2 ∈ L¹`), the far
part under the integral (using that `rkFar 2` is `C¹` with bounded
derivative).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

/-! ## Definitions -/

/-- The vector-valued Riesz convolution of `H : Pos → Pos` with
`rieszKernel 2`. -/
def bp_rieszConv (H : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, ⟪H y, rieszKernel 2 (x - y)⟫_ℝ ∂(volume : Measure Pos)

/-- Near part of the vector-valued Riesz convolution. -/
def bp_rieszConvNear (H : Pos → Pos) (x : Pos) : ℝ :=
  ∫ z : Pos, ⟪H (x - z), rkNear 2 z⟫_ℝ ∂(volume : Measure Pos)

/-- Far part of the vector-valued Riesz convolution. -/
def bp_rieszConvFar (H : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, ⟪H y, rkFar 2 (x - y)⟫_ℝ ∂(volume : Measure Pos)

/-! ## Elementary norm facts -/

lemma bp_norm_innerSL_le (v : Pos) : ‖innerSL ℝ v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w => ?_
  rw [innerSL_apply_apply]
  exact (norm_inner_le_norm v w).trans (mul_comm ‖v‖ ‖w‖ ▸ le_rfl)

lemma bp_norm_le_of_fderiv_bound {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    {D : ℝ} (hD : ∀ x, ‖fderiv ℝ H x‖ ≤ D) (x : Pos) :
    ‖H x‖ ≤ ‖H 0‖ + D * ‖x‖ := by
  have hdiff : ∀ y ∈ (univ : Set Pos), DifferentiableAt ℝ H y :=
    fun y _ => (hH.differentiable one_ne_zero) y
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := H) (C := D) (s := univ) hdiff (fun y _ => hD y) convex_univ
    (mem_univ 0) (mem_univ x)
  have hsplit : H x = (H x - H 0) + H 0 := by abel
  calc ‖H x‖ = ‖(H x - H 0) + H 0‖ := by conv_lhs => rw [hsplit]
    _ ≤ ‖H x - H 0‖ + ‖H 0‖ := norm_add_le _ _
    _ ≤ D * ‖x - 0‖ + ‖H 0‖ := by linarith [hmv]
    _ = ‖H 0‖ + D * ‖x‖ := by rw [sub_zero]; ring

lemma bp_continuous_inner_comp :
    Continuous fun p : (Pos →L[ℝ] Pos) × Pos => (innerSL ℝ p.2).comp p.1 := by
  have hcomp : Continuous fun q : (Pos →L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
      (ContinuousLinearMap.compL ℝ Pos Pos ℝ) q.1 q.2 :=
    (ContinuousLinearMap.compL ℝ Pos Pos ℝ).continuous₂
  have hinner : Continuous fun p : (Pos →L[ℝ] Pos) × Pos => innerSL ℝ p.2 :=
    (innerSL ℝ (E := Pos)).continuous.comp continuous_snd
  exact hcomp.comp (hinner.prodMk continuous_fst)

lemma bp_aestronglyMeasurable_NearIntegrand {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (x : Pos) :
    AEStronglyMeasurable (fun z : Pos => ⟪H (x - z), rkNear 2 z⟫_ℝ)
      (volume : Measure Pos) := by
  have hc : Continuous (fun z : Pos => H (x - z)) :=
    hH.continuous.comp (continuous_const.sub continuous_id)
  exact (Measurable.inner hc.measurable (measurable_rkNear 2)).aestronglyMeasurable

lemma bp_aestronglyMeasurable_NearDeriv {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (x : Pos) :
    AEStronglyMeasurable
      (fun z : Pos => (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z)))
      (volume : Measure Pos) := by
  have hcontD : Continuous (fun z : Pos => fderiv ℝ H z) :=
    hH.continuous_fderiv (by simp)
  have hpair : AEStronglyMeasurable
      (fun z : Pos => (fderiv ℝ H (x - z), rkNear 2 z)) (volume : Measure Pos) :=
    (hcontD.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk
      (measurable_rkNear 2).aestronglyMeasurable
  have hEq : ((fun p : (Pos →L[ℝ] Pos) × Pos => (innerSL ℝ p.2).comp p.1) ∘
      (fun z : Pos => (fderiv ℝ H (x - z), rkNear 2 z))) =
      (fun z : Pos => (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))) := rfl
  rw [← hEq]
  exact bp_continuous_inner_comp.comp_aestronglyMeasurable hpair

lemma bp_integrable_NearIntegrand {H : Pos → Pos} (hH : ContDiff ℝ 1 H) (x : Pos) :
    Integrable (fun z : Pos => ⟪H (x - z), rkNear 2 z⟫_ℝ) (volume : Measure Pos) := by
  obtain ⟨Mx, hMx⟩ := (isCompact_closedBall x (2 : ℝ)).exists_bound_of_continuousOn
    hH.continuous.continuousOn
  have hrk_int : Integrable (fun z : Pos => ‖rkNear 2 z‖) (volume : Measure Pos) :=
    (integrable_rkNear (α := 2) (by norm_num)).norm
  refine (hrk_int.const_mul Mx).mono' (bp_aestronglyMeasurable_NearIntegrand hH x)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ Metric.ball (0 : Pos) 2
  · have hxz : x - z ∈ Metric.closedBall x 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm, show x - z - x = -z by abel, norm_neg]
      exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have h1 : ‖H (x - z)‖ ≤ Mx := hMx _ hxz
    calc |⟪H (x - z), rkNear 2 z⟫_ℝ|
        ≤ ‖H (x - z)‖ * ‖rkNear 2 z‖ := abs_real_inner_le_norm _ _
      _ ≤ Mx * ‖rkNear 2 z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · have hdist : (rkcut.rOut : ℝ) ≤ dist z (0 : Pos) := by
      have h2 : ¬ dist z (0 : Pos) < 2 := by
        intro hlt
        exact hz (by simpa [Metric.mem_ball] using hlt)
      simpa [rkcut] using not_lt.mp h2
    have hzero : rkNear 2 z = 0 := by
      simp [rkNear, rkcut.zero_of_le_dist hdist]
    simp [hzero]

lemma bp_rieszConvNear_hasFDerivAt {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    {D : ℝ} (hD : ∀ x, ‖fderiv ℝ H x‖ ≤ D) (x : Pos) :
    HasFDerivAt (bp_rieszConvNear H)
      (∫ z : Pos, (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))
        ∂(volume : Measure Pos)) x := by
  let F : Pos → Pos → ℝ := fun x' z => ⟪H (x' - z), rkNear 2 z⟫_ℝ
  let F' : Pos → Pos → Pos →L[ℝ] ℝ :=
    fun x' z => (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x' - z))
  have hFuneq : bp_rieszConvNear H = fun x' => ∫ z : Pos, F x' z ∂volume := rfl
  rw [hFuneq]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hrk_int : Integrable (fun z : Pos => ‖rkNear 2 z‖) (volume : Measure Pos) :=
    (integrable_rkNear (α := 2) (by norm_num)).norm
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := ℝ) (H := Pos) (α := Pos)
    (F := F) (F' := F') (bound := fun z => D * ‖rkNear 2 z‖)
    (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x' => bp_aestronglyMeasurable_NearIntegrand hH x'
  · exact bp_integrable_NearIntegrand hH x
  · exact bp_aestronglyMeasurable_NearDeriv hH x
  · refine Filter.Eventually.of_forall fun z x' _ => ?_
    have h1 : ‖(innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x' - z))‖ ≤
        ‖innerSL ℝ (rkNear 2 z)‖ * ‖fderiv ℝ H (x' - z)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    calc ‖F' x' z‖ ≤ ‖innerSL ℝ (rkNear 2 z)‖ * ‖fderiv ℝ H (x' - z)‖ := h1
      _ ≤ ‖rkNear 2 z‖ * D :=
          mul_le_mul (bp_norm_innerSL_le _) (hD _) (norm_nonneg _) (norm_nonneg _)
      _ = D * ‖rkNear 2 z‖ := mul_comm _ _
  · exact hrk_int.const_mul D
  · refine Filter.Eventually.of_forall fun z x' _ => ?_
    have hsub : HasFDerivAt (fun x'' : Pos => x'' - z)
        (ContinuousLinearMap.id ℝ Pos) x' := by
      simpa using (hasFDerivAt_id (x' : Pos)).sub_const z
    have hcomp : HasFDerivAt (fun x'' : Pos => H (x'' - z))
        (fderiv ℝ H (x' - z)) x' :=
      ((hH.differentiable one_ne_zero) (x' - z)).hasFDerivAt.comp x' hsub
    have hlin : HasFDerivAt (fun x'' : Pos => ⟪H (x'' - z), rkNear 2 z⟫_ℝ)
        ((innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x' - z))) x' := by
      have h0 := (ContinuousLinearMap.hasFDerivAt (innerSL ℝ (rkNear 2 z))).comp x' hcomp
      have h0' : HasFDerivAt (fun x'' : Pos => ⟪rkNear 2 z, H (x'' - z)⟫_ℝ)
          ((innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x' - z))) x' := by
        simpa [Function.comp_def] using h0
      have hcomm : (fun x'' : Pos => ⟪rkNear 2 z, H (x'' - z)⟫_ℝ) =
          fun x'' : Pos => ⟪H (x'' - z), rkNear 2 z⟫_ℝ := by
        funext w
        exact real_inner_comm _ _
      rw [hcomm] at h0'
      exact h0'
    exact hlin

/-! ## The far part -/

lemma bp_aestronglyMeasurable_FarIntegrand {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (x : Pos) :
    AEStronglyMeasurable (fun y : Pos => ⟪H y, rkFar 2 (x - y)⟫_ℝ)
      (volume : Measure Pos) := by
  have hfar : Continuous (fun y : Pos => rkFar 2 (x - y)) :=
    (contDiff_rkFar (α := 2) (by norm_num)).continuous.comp
      (continuous_const.sub continuous_id)
  exact (Continuous.inner hH.continuous hfar).aestronglyMeasurable

lemma bp_integrable_FarIntegrand {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (hHint : Integrable H (volume : Measure Pos)) (x : Pos) :
    Integrable (fun y : Pos => ⟪H y, rkFar 2 (x - y)⟫_ℝ) (volume : Measure Pos) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar (α := 2) (by norm_num)
  refine (hHint.norm.const_mul B).mono'
    (bp_aestronglyMeasurable_FarIntegrand hH x) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  calc |⟪H y, rkFar 2 (x - y)⟫_ℝ| ≤ ‖H y‖ * ‖rkFar 2 (x - y)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖H y‖ * B := mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    _ = B * ‖H y‖ := mul_comm _ _

lemma bp_continuous_inner_comp_left :
    Continuous fun p : Pos × (Pos →L[ℝ] Pos) => (innerSL ℝ p.1).comp p.2 := by
  have hcomp : Continuous fun q : (Pos →L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
      (ContinuousLinearMap.compL ℝ Pos Pos ℝ) q.1 q.2 :=
    (ContinuousLinearMap.compL ℝ Pos Pos ℝ).continuous₂
  have hinner : Continuous fun p : Pos × (Pos →L[ℝ] Pos) => innerSL ℝ p.1 :=
    (innerSL ℝ (E := Pos)).continuous.comp continuous_fst
  exact hcomp.comp (hinner.prodMk continuous_snd)

lemma bp_aestronglyMeasurable_FarDeriv {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (x : Pos) :
    AEStronglyMeasurable
      (fun y : Pos => (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y)))
      (volume : Measure Pos) := by
  have hfarc : Continuous (fun y : Pos => fderiv ℝ (rkFar 2) (x - y)) :=
    (continuous_fderiv_rkFar (α := 2) (by norm_num)).comp
      (continuous_const.sub continuous_id)
  have hpair : Continuous fun y : Pos => (H y, fderiv ℝ (rkFar 2) (x - y)) :=
    hH.continuous.prodMk hfarc
  have hEq : ((fun p : Pos × (Pos →L[ℝ] Pos) => (innerSL ℝ p.1).comp p.2) ∘
      (fun y : Pos => (H y, fderiv ℝ (rkFar 2) (x - y)))) =
      (fun y : Pos => (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))) := rfl
  rw [← hEq]
  exact bp_continuous_inner_comp_left.comp_aestronglyMeasurable hpair.aestronglyMeasurable

lemma bp_rieszConvFar_hasFDerivAt {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (hHint : Integrable H (volume : Measure Pos)) (x : Pos) :
    HasFDerivAt (bp_rieszConvFar H)
      (∫ y : Pos, (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))
        ∂(volume : Measure Pos)) x := by
  let F : Pos → Pos → ℝ := fun x' y => ⟪H y, rkFar 2 (x' - y)⟫_ℝ
  let F' : Pos → Pos → Pos →L[ℝ] ℝ :=
    fun x' y => (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x' - y))
  have hFuneq : bp_rieszConvFar H = fun x' => ∫ y : Pos, F x' y ∂volume := rfl
  rw [hFuneq]
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar (α := 2) (by norm_num)
  have hbound_int : Integrable (fun y : Pos => Mfar * ‖H y‖) (volume : Measure Pos) :=
    hHint.norm.const_mul Mfar
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := ℝ) (H := Pos) (α := Pos)
    (F := F) (F' := F') (bound := fun y => Mfar * ‖H y‖)
    (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x' => bp_aestronglyMeasurable_FarIntegrand hH x'
  · exact bp_integrable_FarIntegrand hH hHint x
  · exact bp_aestronglyMeasurable_FarDeriv hH x
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    have h1 : ‖(innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x' - y))‖ ≤
        ‖innerSL ℝ (H y)‖ * ‖fderiv ℝ (rkFar 2) (x' - y)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    calc ‖F' x' y‖ ≤ ‖innerSL ℝ (H y)‖ * ‖fderiv ℝ (rkFar 2) (x' - y)‖ := h1
      _ ≤ ‖H y‖ * Mfar :=
          mul_le_mul (bp_norm_innerSL_le _) (hMfar _) (norm_nonneg _) (norm_nonneg _)
      _ = Mfar * ‖H y‖ := mul_comm _ _
  · exact hbound_int
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    have hsub : HasFDerivAt (fun x'' : Pos => x'' - y)
        (ContinuousLinearMap.id ℝ Pos) x' := by
      simpa using (hasFDerivAt_id (x' : Pos)).sub_const y
    have hfar0 := (((contDiff_rkFar (α := 2) (by norm_num)).differentiable one_ne_zero)
      (x' - y)).hasFDerivAt.comp x' hsub
    have h0 := (ContinuousLinearMap.hasFDerivAt (innerSL ℝ (H y))).comp x' hfar0
    simpa [Function.comp_def, F', F] using h0

/-! ## Gluing near and far parts -/

lemma bp_integrable_NearShifted {H : Pos → Pos} (hH : ContDiff ℝ 1 H) (x : Pos) :
    Integrable (fun y : Pos => ⟪H y, rkNear 2 (x - y)⟫_ℝ) (volume : Measure Pos) := by
  obtain ⟨Mx, hMx⟩ := (isCompact_closedBall x (2 : ℝ)).exists_bound_of_continuousOn
    hH.continuous.continuousOn
  have hrk_int : Integrable (fun y : Pos => ‖rkNear 2 (x - y)‖) (volume : Measure Pos) := by
    have h := (integrable_rkNear (α := 2) (by norm_num)).norm
    have hmp := (volume : Measure Pos).measurePreserving_sub_left x
    exact hmp.integrable_comp_of_integrable h
  have hmeas : AEStronglyMeasurable (fun y : Pos => ⟪H y, rkNear 2 (x - y)⟫_ℝ)
      (volume : Measure Pos) := by
    have hm := Measurable.inner (𝕜 := ℝ) (hH.continuous.measurable)
      ((measurable_rkNear 2).comp ((measurable_const (a := x)).sub measurable_id))
    exact hm.aestronglyMeasurable
  refine (hrk_int.const_mul Mx).mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ Metric.ball x 2
  · have hmem : y ∈ Metric.closedBall x 2 := Metric.ball_subset_closedBall hy
    have h1 : ‖H y‖ ≤ Mx := hMx _ hmem
    calc |⟪H y, rkNear 2 (x - y)⟫_ℝ| ≤ ‖H y‖ * ‖rkNear 2 (x - y)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ Mx * ‖rkNear 2 (x - y)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · have hzero : rkNear 2 (x - y) = 0 := by
      have h2 : ¬ dist (x - y) (0 : Pos) < 2 := by
        intro hlt
        apply hy
        rw [Metric.mem_ball, dist_eq_norm]
        have hlt' : ‖x - y‖ < 2 := by simpa [dist_zero_right] using hlt
        have hrev : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
        rw [hrev]
        exact hlt'
      have hdist : (rkcut.rOut : ℝ) ≤ dist (x - y) (0 : Pos) := by
        simpa [rkcut] using not_lt.mp h2
      simp [rkNear, rkcut.zero_of_le_dist hdist]
    simp [hzero]

lemma bp_rieszConv_eq_near_add_far {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (hHint : Integrable H (volume : Measure Pos)) (x : Pos) :
    bp_rieszConv H x = bp_rieszConvNear H x + bp_rieszConvFar H x := by
  have hnear_int := bp_integrable_NearShifted hH x
  have hfar_int := bp_integrable_FarIntegrand hH hHint x
  have hsplit : (fun y : Pos => ⟪H y, rieszKernel 2 (x - y)⟫_ℝ) =
      fun y : Pos => ⟪H y, rkNear 2 (x - y)⟫_ℝ + ⟪H y, rkFar 2 (x - y)⟫_ℝ := by
    funext y
    rw [← inner_add_right, rkNear_add_rkFar]
  unfold bp_rieszConv bp_rieszConvNear bp_rieszConvFar
  rw [hsplit, integral_add hnear_int hfar_int]
  congr 1
  have hshift := integral_sub_left_eq_self
    (fun z : Pos => ⟪H (x - z), rkNear 2 z⟫_ℝ) (volume : Measure Pos) x
  have hfun : (fun y : Pos => ⟪H y, rkNear 2 (x - y)⟫_ℝ) =
      fun y : Pos => ⟪H (x - (x - y)), rkNear 2 (x - y)⟫_ℝ := by
    funext y
    rw [sub_sub_cancel]
  rw [hfun]
  exact hshift

/-! ## The combined differentiability theorem and bounds -/

/-- Derivative candidate of the near part. -/
def bp_rieszConvDNear (H : Pos → Pos) (x : Pos) : Pos →L[ℝ] ℝ :=
  ∫ z : Pos, (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))
    ∂(volume : Measure Pos)

/-- Derivative candidate of the far part. -/
def bp_rieszConvDFar (H : Pos → Pos) (x : Pos) : Pos →L[ℝ] ℝ :=
  ∫ y : Pos, (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))
    ∂(volume : Measure Pos)

theorem bp_rieszConv_hasFDerivAt {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    {D : ℝ} (hD : ∀ x, ‖fderiv ℝ H x‖ ≤ D) (hHint : Integrable H (volume : Measure Pos))
    (x : Pos) :
    HasFDerivAt (bp_rieszConv H) (bp_rieszConvDNear H x + bp_rieszConvDFar H x) x := by
  have heq : bp_rieszConv H = fun x' => bp_rieszConvNear H x' + bp_rieszConvFar H x' := by
    funext x'
    exact bp_rieszConv_eq_near_add_far hH hHint x'
  rw [heq]
  exact (bp_rieszConvNear_hasFDerivAt hH hD x).add (bp_rieszConvFar_hasFDerivAt hH hHint x)

/-- A fixed nonnegative bound for the derivative of `rkFar 2`. -/
noncomputable def bp_rkFarDerivBound : ℝ :=
  Classical.choose (exists_bound_fderiv_rkFar (α := 2) (by norm_num))

lemma bp_rkFarDerivBound_nonneg : 0 ≤ bp_rkFarDerivBound :=
  (Classical.choose_spec (exists_bound_fderiv_rkFar (α := 2) (by norm_num))).1

lemma bp_norm_fderiv_rkFar_le (z : Pos) :
    ‖fderiv ℝ (rkFar 2) z‖ ≤ bp_rkFarDerivBound :=
  (Classical.choose_spec (exists_bound_fderiv_rkFar (α := 2) (by norm_num))).2 z

theorem bp_rieszConv_fderiv_norm_le {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    {D : ℝ} (hD : ∀ x, ‖fderiv ℝ H x‖ ≤ D) (hHint : Integrable H (volume : Measure Pos))
    (x : Pos) :
    ‖fderiv ℝ (bp_rieszConv H) x‖ ≤
      D * (∫ z : Pos, ‖rkNear 2 z‖ ∂(volume : Measure Pos)) +
        bp_rkFarDerivBound * (∫ y : Pos, ‖H y‖ ∂(volume : Measure Pos)) := by
  set Mfar : ℝ := bp_rkFarDerivBound with hMfar_def
  have hMfar0 : 0 ≤ Mfar := bp_rkFarDerivBound_nonneg
  have hMfar : ∀ z : Pos, ‖fderiv ℝ (rkFar 2) z‖ ≤ Mfar := fun z => bp_norm_fderiv_rkFar_le z
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hder := bp_rieszConv_hasFDerivAt hH hD hHint x
  rw [hder.fderiv]
  have hnear : ‖bp_rieszConvDNear H x‖ ≤
      D * (∫ z : Pos, ‖rkNear 2 z‖ ∂(volume : Measure Pos)) := by
    unfold bp_rieszConvDNear
    have hint : Integrable (fun z : Pos =>
        (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))) (volume : Measure Pos) := by
      refine ((integrable_rkNear (α := 2) (by norm_num)).norm.const_mul D).mono'
        (bp_aestronglyMeasurable_NearDeriv hH x) (Filter.Eventually.of_forall fun z => ?_)
      calc ‖(innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))‖
          ≤ ‖innerSL ℝ (rkNear 2 z)‖ * ‖fderiv ℝ H (x - z)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖rkNear 2 z‖ * D :=
            mul_le_mul (bp_norm_innerSL_le _) (hD _) (norm_nonneg _) (norm_nonneg _)
        _ = D * ‖rkNear 2 z‖ := mul_comm _ _
    calc ‖∫ z : Pos, (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))∂(volume : Measure Pos)‖
        ≤ ∫ z : Pos, ‖(innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))‖
            ∂(volume : Measure Pos) := norm_integral_le_integral_norm _
      _ ≤ ∫ z : Pos, D * ‖rkNear 2 z‖ ∂(volume : Measure Pos) := by
          refine integral_mono hint.norm
            (((integrable_rkNear (α := 2) (by norm_num)).norm).const_mul D) ?_
          intro z
          calc ‖(innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))‖
              ≤ ‖innerSL ℝ (rkNear 2 z)‖ * ‖fderiv ℝ H (x - z)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖rkNear 2 z‖ * D :=
                mul_le_mul (bp_norm_innerSL_le _) (hD _) (norm_nonneg _) (norm_nonneg _)
            _ = D * ‖rkNear 2 z‖ := mul_comm _ _
      _ = D * (∫ z : Pos, ‖rkNear 2 z‖ ∂(volume : Measure Pos)) :=
          integral_const_mul _ _
  have hfar : ‖bp_rieszConvDFar H x‖ ≤
      Mfar * (∫ y : Pos, ‖H y‖ ∂(volume : Measure Pos)) := by
    unfold bp_rieszConvDFar
    have hint : Integrable (fun y : Pos =>
        (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))) (volume : Measure Pos) := by
      refine (hHint.norm.const_mul Mfar).mono'
        (bp_aestronglyMeasurable_FarDeriv hH x) (Filter.Eventually.of_forall fun y => ?_)
      calc ‖(innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))‖
          ≤ ‖innerSL ℝ (H y)‖ * ‖fderiv ℝ (rkFar 2) (x - y)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖H y‖ * Mfar :=
            mul_le_mul (bp_norm_innerSL_le _) (hMfar _) (norm_nonneg _) (norm_nonneg _)
        _ = Mfar * ‖H y‖ := mul_comm _ _
    calc ‖∫ y : Pos, (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))∂(volume : Measure Pos)‖
        ≤ ∫ y : Pos, ‖(innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))‖
            ∂(volume : Measure Pos) := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, Mfar * ‖H y‖ ∂(volume : Measure Pos) := by
          refine integral_mono hint.norm (hHint.norm.const_mul Mfar) ?_
          intro y
          calc ‖(innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))‖
              ≤ ‖innerSL ℝ (H y)‖ * ‖fderiv ℝ (rkFar 2) (x - y)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖H y‖ * Mfar :=
                mul_le_mul (bp_norm_innerSL_le _) (hMfar _) (norm_nonneg _) (norm_nonneg _)
            _ = Mfar * ‖H y‖ := mul_comm _ _
      _ = Mfar * (∫ y : Pos, ‖H y‖ ∂(volume : Measure Pos)) :=
          integral_const_mul _ _
  calc ‖bp_rieszConvDNear H x + bp_rieszConvDFar H x‖
      ≤ ‖bp_rieszConvDNear H x‖ + ‖bp_rieszConvDFar H x‖ := norm_add_le _ _
    _ ≤ D * (∫ z : Pos, ‖rkNear 2 z‖ ∂(volume : Measure Pos)) +
          Mfar * (∫ y : Pos, ‖H y‖ ∂(volume : Measure Pos)) := add_le_add hnear hfar

/-! ## Continuity of the derivative (global `C¹` regularity) -/

lemma bp_continuous_DNear {H : Pos → Pos} (hH : ContDiff ℝ 1 H) {D : ℝ}
    (hD : ∀ x, ‖fderiv ℝ H x‖ ≤ D) :
    Continuous (bp_rieszConvDNear H) := by
  unfold bp_rieszConvDNear
  refine continuous_of_dominated (μ := (volume : Measure Pos))
    (bound := fun z : Pos => D * ‖rkNear 2 z‖) ?_ ?_ ?_ ?_
  · intro x
    exact bp_aestronglyMeasurable_NearDeriv hH x
  · intro x
    refine Filter.Eventually.of_forall fun z => ?_
    calc ‖(innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))‖
        ≤ ‖innerSL ℝ (rkNear 2 z)‖ * ‖fderiv ℝ H (x - z)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖rkNear 2 z‖ * D :=
          mul_le_mul (bp_norm_innerSL_le _) (hD _) (norm_nonneg _) (norm_nonneg _)
      _ = D * ‖rkNear 2 z‖ := mul_comm _ _
  · exact ((integrable_rkNear (α := 2) (by norm_num)).norm).const_mul D
  · refine Filter.Eventually.of_forall fun z => ?_
    have h1 : Continuous fun x : Pos => fderiv ℝ H (x - z) :=
      (hH.continuous_fderiv (by simp)).comp (continuous_id.sub continuous_const)
    have hpair : Continuous fun x : Pos => (fderiv ℝ H (x - z), rkNear 2 z) :=
      h1.prodMk continuous_const
    have hEq : ((fun p : (Pos →L[ℝ] Pos) × Pos => (innerSL ℝ p.2).comp p.1) ∘
        (fun x : Pos => (fderiv ℝ H (x - z), rkNear 2 z))) =
        (fun x : Pos => (innerSL ℝ (rkNear 2 z)).comp (fderiv ℝ H (x - z))) := rfl
    rw [← hEq]
    exact bp_continuous_inner_comp.comp hpair

lemma bp_continuous_DFar {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    (hHint : Integrable H (volume : Measure Pos)) :
    Continuous (bp_rieszConvDFar H) := by
  unfold bp_rieszConvDFar
  refine continuous_of_dominated (μ := (volume : Measure Pos))
    (bound := fun y : Pos => bp_rkFarDerivBound * ‖H y‖) ?_ ?_ ?_ ?_
  · intro x
    exact bp_aestronglyMeasurable_FarDeriv hH x
  · intro x
    refine Filter.Eventually.of_forall fun y => ?_
    calc ‖(innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))‖
        ≤ ‖innerSL ℝ (H y)‖ * ‖fderiv ℝ (rkFar 2) (x - y)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖H y‖ * bp_rkFarDerivBound :=
          mul_le_mul (bp_norm_innerSL_le _) (bp_norm_fderiv_rkFar_le _) (norm_nonneg _)
            (norm_nonneg _)
      _ = bp_rkFarDerivBound * ‖H y‖ := mul_comm _ _
  · exact hHint.norm.const_mul bp_rkFarDerivBound
  · refine Filter.Eventually.of_forall fun y => ?_
    have h1 : Continuous fun x : Pos => fderiv ℝ (rkFar 2) (x - y) :=
      (continuous_fderiv_rkFar (α := 2) (by norm_num)).comp
        (continuous_id.sub continuous_const)
    have hpair : Continuous fun x : Pos => (H y, fderiv ℝ (rkFar 2) (x - y)) :=
      continuous_const.prodMk h1
    have hEq : ((fun p : Pos × (Pos →L[ℝ] Pos) => (innerSL ℝ p.1).comp p.2) ∘
        (fun x : Pos => (H y, fderiv ℝ (rkFar 2) (x - y)))) =
        (fun x : Pos => (innerSL ℝ (H y)).comp (fderiv ℝ (rkFar 2) (x - y))) := rfl
    rw [← hEq]
    exact bp_continuous_inner_comp_left.comp hpair

theorem bp_rieszConv_contDiff {H : Pos → Pos} (hH : ContDiff ℝ 1 H)
    {D : ℝ} (hD : ∀ x, ‖fderiv ℝ H x‖ ≤ D) (hHint : Integrable H (volume : Measure Pos)) :
    ContDiff ℝ 1 (bp_rieszConv H) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (bp_rieszConv_hasFDerivAt hH hD hHint x).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (bp_rieszConv H) =
      fun x : Pos => bp_rieszConvDNear H x + bp_rieszConvDFar H x := by
    funext x
    exact (bp_rieszConv_hasFDerivAt hH hD hHint x).fderiv
  rw [hfeq]
  exact (bp_continuous_DNear hH hD).add (bp_continuous_DFar hH hHint)

end

end RieszChaos.ProofsB
