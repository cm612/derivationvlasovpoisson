module

public import VPFPChaos.Tracking.A2.PotentialCalculus

/-!
# A2: decay and integrability of the auxiliary convolutions

We prove that `u = DK_a * Q`, `R = φ_a * Q`, `v = φ_a * div Q` and `w = g_a * div Q`
have the regularity and decay needed for the integration-by-parts proof of the uniform
`L²` second Riesz bound.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- A function with compact support has a positive radius bounding its support. -/
lemma trkA2_exists_support_radius {g : Pos → ℝ} (hgs : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Pos, g z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pos)).mp
    hgs.isCompact.isBounded
  refine ⟨max R0 0 + 1, by positivity, fun z hz => ?_⟩
  have hmem : z ∈ tsupport g := subset_closure hz
  have hzle : ‖z‖ ≤ R0 := by
    have h := hR0 hmem
    simpa [mem_closedBall, dist_zero_right] using h
  linarith [le_max_left R0 0]

/-- `R = φ_a * Q` is continuous. -/
lemma trkA2_R_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Continuous (trkA2_R φ a Q) := by
  unfold trkA2_R
  exact HasCompactSupport.continuous_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure Pos))
    hQs ((trkA2_phiA_contDiff hφ a).continuous.locallyIntegrable) hQ.continuous

/-- `R = φ_a * Q` has compact support. -/
lemma trkA2_R_hasCompactSupport {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQs : HasCompactSupport Q) :
    HasCompactSupport (trkA2_R φ a Q) := by
  unfold trkA2_R
  exact HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := (volume : Measure Pos)) (trkA2_phiA_hasCompactSupport hφ ha) hQs

/-- `v = φ_a * div Q` is continuous. -/
lemma trkA2_phiDivQ_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Continuous (trkA2_phiDivQ φ a Q) := by
  unfold trkA2_phiDivQ
  exact HasCompactSupport.continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Pos))
    (trkA2_div_hasCompactSupport hQ hQs)
    ((trkA2_phiA_contDiff hφ a).continuous.locallyIntegrable)
    (trkA2_div_continuous hQ)

/-- `v = φ_a * div Q` has compact support. -/
lemma trkA2_phiDivQ_hasCompactSupport {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    HasCompactSupport (trkA2_phiDivQ φ a Q) := by
  unfold trkA2_phiDivQ
  exact HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure Pos)) (trkA2_phiA_hasCompactSupport hφ ha)
    (trkA2_div_hasCompactSupport hQ hQs)

/-- `u = DK_a * Q` is continuous. -/
lemma trkA2_DKQ_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Continuous (trkA2_DKQ φ a Q) := by
  have hEq : trkA2_DKQ φ a Q =
      MeasureTheory.convolution (trkA2_div Q) (trkA2_K φ a)
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure Pos) := by
    funext y
    rw [trkA2_DKQ_eq_conv_div hφ ha hQ hQs y, MeasureTheory.convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [ContinuousLinearMap.lsmul_apply]
  rw [hEq]
  exact HasCompactSupport.continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure Pos))
    (trkA2_div_hasCompactSupport hQ hQs) (trkA2_div_continuous hQ)
    ((trkA2_K_contDiff hφ ha).continuous.locallyIntegrable)

/-- `w = g_a * div Q` is continuous. -/
lemma trkA2_w_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Continuous (trkA2_w φ a Q) := by
  unfold trkA2_w
  exact HasCompactSupport.continuous_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Pos))
    (trkA2_div_hasCompactSupport hQ hQs) (trkA2_div_continuous hQ)
    ((trkA2_newton_contDiff hφ a).continuous.locallyIntegrable)

/-- Elementary scaling of the inverse-square power. -/
lemma trkA2_half_rpow_two (r : ℝ) (hr : 0 < r) :
    (r / 2) ^ (-(2 : ℝ)) = 4 * r ^ (-(2 : ℝ)) := by
  rw [Real.div_rpow hr.le (by norm_num)]
  have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = (4 : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h2]
  field_simp

/-- Decay of `u = DK_a * Q` at infinity. -/
lemma trkA2_DKQ_decay {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ y : Pos, R ≤ ‖y‖ →
      ‖trkA2_DKQ φ a Q y‖ ≤ C * ‖y‖ ^ (-(2 : ℝ)) := by
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  obtain ⟨Rq, hRqpos, hRq⟩ := trkA2_exists_support_radius hdiv_cs
  set R : ℝ := 2 * (Rq + a + 1) with hRdef
  have hRpos : 0 < R := by positivity
  set C : ℝ := 16 * ∫ z : Pos, ‖trkA2_div Q z‖ with hCdef
  have hC0 : 0 ≤ C := by
    refine mul_nonneg (by norm_num) ?_
    exact integral_nonneg (fun z => norm_nonneg _)
  refine ⟨C, R, hC0, hRpos, fun y hy => ?_⟩
  have hypos : 0 < ‖y‖ := lt_of_lt_of_le hRpos hy
  have hlarge : Rq + a < ‖y‖ / 2 := by
    calc Rq + a < Rq + a + 1 := by linarith
      _ = R / 2 := by rw [hRdef]; ring
      _ ≤ ‖y‖ / 2 := by linarith
  have hnorm_le : ‖trkA2_DKQ φ a Q y‖ ≤
      ∫ z : Pos, ‖trkA2_div Q z • trkA2_K φ a (y - z)‖ := by
    rw [trkA2_DKQ_eq_conv_div hφ ha hQ hQs y]
    exact norm_integral_le_integral_norm _
  have hpoint : ∀ z : Pos, ‖trkA2_div Q z • trkA2_K φ a (y - z)‖ ≤
      ‖trkA2_div Q z‖ * (16 * ‖y‖ ^ (-(2 : ℝ))) := by
    intro z
    by_cases hz : trkA2_div Q z = 0
    · simp [hz]
    · have hzle : ‖z‖ ≤ Rq := hRq z hz
      have hyz : ‖y‖ / 2 ≤ ‖y - z‖ := by
        have h1 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
          calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
            _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        linarith
      have hyz_a : a ≤ ‖y - z‖ := by
        have hRq0 : 0 ≤ Rq := le_of_lt hRqpos
        linarith
      have hKdec := trkA2_K_decay hφ ha (x := y - z) hyz_a
      have hKbound : ‖trkA2_K φ a (y - z)‖ ≤ 16 * ‖y‖ ^ (-(2 : ℝ)) := by
        refine hKdec.trans ?_
        have hpow : ‖y - z‖ ^ (-(2 : ℝ)) ≤ (‖y‖ / 2) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hyz (by norm_num)
        rw [trkA2_half_rpow_two ‖y‖ hypos] at hpow
        linarith
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hKbound (norm_nonneg _)
  have hint_lhs : Integrable (fun z : Pos => ‖trkA2_div Q z • trkA2_K φ a (y - z)‖) := by
    have hvec := trkA2_integrable_mul_compact_vec
      (f := trkA2_div Q) (g := fun z : Pos => trkA2_K φ a (y - z))
      hdiv_cont hdiv_cs
      ((trkA2_K_contDiff hφ ha).continuous.comp (continuous_const.sub continuous_id))
    exact hvec.norm
  have hcs_norm : HasCompactSupport (fun z : Pos => ‖trkA2_div Q z‖) :=
    hdiv_cs.comp_left (g := norm) (by simp)
  have hdiv_int_norm : Integrable (fun z : Pos => ‖trkA2_div Q z‖) :=
    hdiv_cont.norm.integrable_of_hasCompactSupport hcs_norm
  have hint_rhs : Integrable (fun z : Pos =>
      ‖trkA2_div Q z‖ * (16 * ‖y‖ ^ (-(2 : ℝ)))) :=
    hdiv_int_norm.mul_const _
  calc ‖trkA2_DKQ φ a Q y‖
      ≤ ∫ z : Pos, ‖trkA2_div Q z • trkA2_K φ a (y - z)‖ := hnorm_le
    _ ≤ ∫ z : Pos, ‖trkA2_div Q z‖ * (16 * ‖y‖ ^ (-(2 : ℝ))) :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = (∫ z : Pos, ‖trkA2_div Q z‖) * (16 * ‖y‖ ^ (-(2 : ℝ))) := by
        rw [integral_mul_const]
    _ = C * ‖y‖ ^ (-(2 : ℝ)) := by rw [hCdef]; ring

/-- Decay of the Newton potential `w = g_a * div Q` at infinity, using the zero mean
of `div Q`. -/
lemma trkA2_w_decay {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ y : Pos, R ≤ ‖y‖ →
      |trkA2_w φ a Q y| ≤ C * ‖y‖ ^ (-(2 : ℝ)) := by
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  have hdiv_int : Integrable (trkA2_div Q) :=
    hdiv_cont.integrable_of_hasCompactSupport hdiv_cs
  obtain ⟨Rq, hRqpos, hRq⟩ := trkA2_exists_support_radius hdiv_cs
  set R : ℝ := 2 * (Rq + a + 1) with hRdef
  have hRpos : 0 < R := by positivity
  set C : ℝ := 16 * Rq * ∫ z : Pos, ‖trkA2_div Q z‖ with hCdef
  have hC0 : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg (by norm_num) hRqpos.le) ?_
    exact integral_nonneg (fun z => norm_nonneg _)
  refine ⟨C, R, hC0, hRpos, fun y hy => ?_⟩
  have hypos : 0 < ‖y‖ := lt_of_lt_of_le hRpos hy
  have hlarge : Rq + a < ‖y‖ / 2 := by
    calc Rq + a < Rq + a + 1 := by linarith
      _ = R / 2 := by rw [hRdef]; ring
      _ ≤ ‖y‖ / 2 := by linarith
  -- Mean-value bound on the segment between `y` and `y - z`.
  have hdiff_bound : ∀ z : Pos, trkA2_div Q z ≠ 0 →
      |trkA2_newton φ a (y - z) - trkA2_newton φ a y| ≤
        16 * ‖y‖ ^ (-(2 : ℝ)) * ‖z‖ := by
    intro z hz
    have hzle : ‖z‖ ≤ Rq := hRq z hz
    have hconv : Convex ℝ (closedBall y Rq) := convex_closedBall y Rq
    have hmem_y : y ∈ closedBall y Rq := by
      simp [hRqpos.le]
    have hmem_yz : y - z ∈ closedBall y Rq := by
      simp only [mem_closedBall, dist_eq_norm]
      rw [show y - z - y = -z by abel, norm_neg]
      exact hzle
    have hdiff : ∀ w ∈ closedBall y Rq, DifferentiableAt ℝ (trkA2_newton φ a) w :=
      fun w _ => ((trkA2_newton_contDiff hφ a).differentiable (by simp)) w
    have hderiv_bound : ∀ w ∈ closedBall y Rq,
        ‖fderiv ℝ (trkA2_newton φ a) w‖ ≤ 16 * ‖y‖ ^ (-(2 : ℝ)) := by
      intro w hw
      have hdist : ‖w - y‖ ≤ Rq := by
        simpa [mem_closedBall, dist_eq_norm] using hw
      have hw_norm : ‖y‖ - Rq ≤ ‖w‖ := by
        have h1 : ‖y‖ ≤ ‖w‖ + ‖w - y‖ := by
          calc ‖y‖ = ‖w - (w - y)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖w‖ + ‖w - y‖ := norm_sub_le _ _
        linarith
      have hw_ge : ‖y‖ / 2 ≤ ‖w‖ := by linarith
      have ha_le : a ≤ ‖w‖ := by
        have hRq0 : 0 ≤ Rq := le_of_lt hRqpos
        linarith
      rw [trkA2_fderiv_newton hφ ha w, norm_neg, innerSL_apply_norm]
      refine (trkA2_K_decay hφ ha (x := w) ha_le).trans ?_
      have hpow : ‖w‖ ^ (-(2 : ℝ)) ≤ (‖y‖ / 2) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge (by norm_num)
      rw [trkA2_half_rpow_two ‖y‖ hypos] at hpow
      linarith
    have hmean := hconv.norm_image_sub_le_of_norm_fderiv_le
      (f := trkA2_newton φ a) hdiff hderiv_bound hmem_yz hmem_y
    have hdist2 : ‖y - (y - z)‖ = ‖z‖ := by rw [sub_sub_cancel]
    rw [← Real.norm_eq_abs, norm_sub_rev]
    simpa [hdist2] using hmean
  -- Replace `g_a(y - z)` by the difference using `∫ div Q = 0`.
  have hzero_div : ∫ z : Pos, trkA2_div Q z = 0 := trkA2_integral_div_zero hQ hQs
  have hint1 : Integrable (fun z : Pos =>
      trkA2_div Q z * trkA2_newton φ a (y - z)) :=
    trkA2_integrable_mul_compact hdiv_cont hdiv_cs
      ((trkA2_newton_contDiff hφ a).continuous.comp (continuous_const.sub continuous_id))
  have hint2 : Integrable (fun z : Pos => trkA2_div Q z * trkA2_newton φ a y) :=
    hdiv_int.mul_const _
  have hstep1 : (∫ z : Pos, trkA2_div Q z * trkA2_newton φ a (y - z)) -
      (∫ z : Pos, trkA2_div Q z * trkA2_newton φ a y) =
      ∫ z : Pos, (trkA2_div Q z * trkA2_newton φ a (y - z) -
        trkA2_div Q z * trkA2_newton φ a y) := by
    exact (integral_sub
      (f := fun z : Pos => trkA2_div Q z * trkA2_newton φ a (y - z))
      (g := fun z : Pos => trkA2_div Q z * trkA2_newton φ a y)
      hint1 hint2).symm
  have hstep2 : (∫ z : Pos, trkA2_div Q z * trkA2_newton φ a y) = 0 := by
    rw [integral_mul_const, hzero_div, zero_mul]
  have hstep3 : (∫ z : Pos, (trkA2_div Q z * trkA2_newton φ a (y - z) -
        trkA2_div Q z * trkA2_newton φ a y)) =
      ∫ z : Pos, trkA2_div Q z *
        (trkA2_newton φ a (y - z) - trkA2_newton φ a y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  have hw_eq : trkA2_w φ a Q y =
      ∫ z : Pos, trkA2_div Q z *
        (trkA2_newton φ a (y - z) - trkA2_newton φ a y) := by
    calc trkA2_w φ a Q y
        = ∫ z : Pos, trkA2_div Q z * trkA2_newton φ a (y - z) :=
            trkA2_w_apply φ a Q y
      _ = (∫ z : Pos, trkA2_div Q z * trkA2_newton φ a (y - z)) - 0 := by
            rw [sub_zero]
      _ = (∫ z : Pos, trkA2_div Q z * trkA2_newton φ a (y - z)) -
            (∫ z : Pos, trkA2_div Q z * trkA2_newton φ a y) := by rw [hstep2]
      _ = ∫ z : Pos, (trkA2_div Q z * trkA2_newton φ a (y - z) -
            trkA2_div Q z * trkA2_newton φ a y) := hstep1
      _ = ∫ z : Pos, trkA2_div Q z *
            (trkA2_newton φ a (y - z) - trkA2_newton φ a y) := hstep3
  have hnorm_diff : ∀ z : Pos,
      |trkA2_div Q z * (trkA2_newton φ a (y - z) - trkA2_newton φ a y)| ≤
        ‖trkA2_div Q z‖ * (16 * ‖y‖ ^ (-(2 : ℝ)) * Rq) := by
    intro z
    by_cases hz : trkA2_div Q z = 0
    · simp [hz]
    · have hzle : ‖z‖ ≤ Rq := hRq z hz
      have hd := hdiff_bound z hz
      rw [abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine hd.trans ?_
      have hc0 : 0 ≤ 16 * ‖y‖ ^ (-(2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      exact mul_le_mul_of_nonneg_left hzle hc0
  have hprod_int : Integrable (fun z : Pos =>
      trkA2_div Q z * (trkA2_newton φ a (y - z) - trkA2_newton φ a y)) :=
    trkA2_integrable_mul_compact hdiv_cont hdiv_cs
      (((trkA2_newton_contDiff hφ a).continuous.comp
        (continuous_const.sub continuous_id)).sub continuous_const)
  have hprod_abs_int : Integrable (fun z : Pos =>
      |trkA2_div Q z * (trkA2_newton φ a (y - z) - trkA2_newton φ a y)|) :=
    hprod_int.norm
  have hcs_norm : HasCompactSupport (fun z : Pos => ‖trkA2_div Q z‖) :=
    hdiv_cs.comp_left (g := norm) (by simp)
  have hdiv_int_norm : Integrable (fun z : Pos => ‖trkA2_div Q z‖) :=
    hdiv_cont.norm.integrable_of_hasCompactSupport hcs_norm
  have hrhs_int : Integrable (fun z : Pos =>
      ‖trkA2_div Q z‖ * (16 * ‖y‖ ^ (-(2 : ℝ)) * Rq)) :=
    hdiv_int_norm.mul_const _
  calc |trkA2_w φ a Q y|
      = |∫ z : Pos, trkA2_div Q z *
          (trkA2_newton φ a (y - z) - trkA2_newton φ a y)| := by rw [hw_eq]
    _ ≤ ∫ z : Pos, |trkA2_div Q z *
          (trkA2_newton φ a (y - z) - trkA2_newton φ a y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : Pos, ‖trkA2_div Q z‖ * (16 * ‖y‖ ^ (-(2 : ℝ)) * Rq) :=
        integral_mono hprod_abs_int hrhs_int hnorm_diff
    _ = (∫ z : Pos, ‖trkA2_div Q z‖) * (16 * ‖y‖ ^ (-(2 : ℝ)) * Rq) := by
        rw [integral_mul_const]
    _ = C * ‖y‖ ^ (-(2 : ℝ)) := by rw [hCdef]; ring

/-- `‖u‖²` is integrable for `u = DK_a * Q`. -/
lemma trkA2_DKQ_integrable_sq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Integrable (fun y : Pos => ‖trkA2_DKQ φ a Q y‖ ^ 2) (volume : Measure Pos) := by
  obtain ⟨C, R, hC, hR, hdec⟩ := trkA2_DKQ_decay hφ ha hQ hQs
  exact trkA2_integrable_sq_of_decay (trkA2_DKQ_continuous hφ ha hQ hQs) hC hR hdec

/-- `w²` is integrable for `w = g_a * div Q`. -/
lemma trkA2_w_integrable_sq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Integrable (fun y : Pos => (trkA2_w φ a Q y) ^ 2) (volume : Measure Pos) := by
  obtain ⟨C, R, hC, hR, hdec⟩ := trkA2_w_decay hφ ha hQ hQs
  have hdec' : ∀ y : Pos, R ≤ ‖y‖ →
      ‖trkA2_w φ a Q y‖ ≤ C * ‖y‖ ^ (-(2 : ℝ)) := by
    intro y hy
    simpa [Real.norm_eq_abs] using hdec y hy
  have h := trkA2_integrable_sq_of_decay (trkA2_w_continuous hφ hQ hQs) hC hR hdec'
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

/-- The product of two functions whose squares are integrable is integrable. -/
lemma trkA2_integrable_mul_of_sq {f g : Pos → ℝ}
    (hfm : AEStronglyMeasurable f (volume : Measure Pos))
    (hgm : AEStronglyMeasurable g (volume : Measure Pos))
    (hf : Integrable (fun y : Pos => f y ^ 2) (volume : Measure Pos))
    (hg : Integrable (fun y : Pos => g y ^ 2) (volume : Measure Pos)) :
    Integrable (fun y : Pos => f y * g y) (volume : Measure Pos) := by
  have hdom : Integrable (fun y : Pos => (1 / 2 : ℝ) * (f y ^ 2 + g y ^ 2))
      (volume : Measure Pos) := (hf.add hg).const_mul (1 / 2 : ℝ)
  refine hdom.mono' (hfm.mul hgm) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h2 : 2 * |f y| * |g y| ≤ |f y| ^ 2 + |g y| ^ 2 := by
    nlinarith [sq_nonneg (|f y| - |g y|)]
  rw [sq_abs, sq_abs] at h2
  linarith

end VPFPChaos.Tracking.A2
