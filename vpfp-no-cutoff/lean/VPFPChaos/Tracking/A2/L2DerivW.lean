module

public import VPFPChaos.Tracking.A2.L2Identities
public import VPFPChaos.Tracking.A2.KernelDecay

/-!
# A2: derivatives of `w`, coordinate regularity of `u`, and integrability

This file proves the remaining first-order identities and integrability facts needed
for the integration-by-parts proof of the uniform `L²` second Riesz bound.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- `HasFDerivAt` form of the derivative of a coordinate of `R = φ_a * Q`. -/
lemma trkA2_R_coord_hasFDerivAt {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (j : Fin 3) (y : Pos) :
    HasFDerivAt (fun w : Pos => (trkA2_R φ a Q w) j)
      (∫ z : Pos, Q z j • fderiv ℝ (trkA2_phiA φ a) (y - z)) y := by
  have hphi_cd : ContDiff ℝ 1 (trkA2_phiA φ a) :=
    (trkA2_phiA_contDiff hφ a).of_le (by simp)
  have hqj_cont : Continuous (fun z : Pos => Q z j) :=
    (trkA2_coord_contDiff hQ j).continuous
  have hqj_cs : HasCompactSupport (fun z : Pos => Q z j) :=
    trkA2_coord_hasCompactSupport hQs j
  have hder := trkA2_hasFDerivAt_param_conv hphi_cd hqj_cont hqj_cs y
  have hfun : (fun w : Pos => ∫ z : Pos, Q z j * trkA2_phiA φ a (w - z)) =
      fun w : Pos => (trkA2_R φ a Q w) j := by
    funext w
    rw [trkA2_R_coord_apply hφ hQ hQs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  rw [hfun] at hder
  exact hder

/-- The derivative of the `i`-th coordinate of `R = φ_a * Q` in direction `e_i` is
integrable. -/
lemma trkA2_fderiv_R_coord_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Integrable (fun x : Pos => fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) i) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) (volume : Measure Pos) := by
  let g : Pos → ℝ := fun z : Pos => fderiv ℝ (fun w : Pos => Q w i) z
    (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hqi_cs : HasCompactSupport (fun w : Pos => Q w i) :=
    trkA2_coord_hasCompactSupport hQs i
  have hg_cs : HasCompactSupport g := by
    have h1 : HasCompactSupport (fun z : Pos => fderiv ℝ (fun w : Pos => Q w i) z) :=
      hqi_cs.fderiv (𝕜 := ℝ)
    exact h1.comp_left
      (g := fun L : Pos →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) (by simp)
  have hg_cont : Continuous g :=
    ((trkA2_coord_contDiff hQ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hEq : (fun x : Pos => fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      MeasureTheory.convolution (trkA2_phiA φ a) g
        (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure Pos) := by
    funext x
    rw [trkA2_fderiv_R_coord hφ hQ hQs i x, MeasureTheory.convolution_mul_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  rw [hEq]
  exact (HasCompactSupport.continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Pos))
    hg_cs ((trkA2_phiA_contDiff hφ a).continuous.locallyIntegrable) hg_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
      (μ := (volume : Measure Pos)) (trkA2_phiA_hasCompactSupport hφ ha) hg_cs)

/-- `w = g_a * div Q` has Fréchet derivative `-innerSL(u)`. -/
theorem trkA2_w_hasFDerivAt {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) (y : Pos) :
    HasFDerivAt (trkA2_w φ a Q)
      (- innerSL ℝ (trkA2_DKQ φ a Q y)) y := by
  have hg_cd : ContDiff ℝ 1 (trkA2_newton φ a) :=
    (trkA2_newton_contDiff hφ a).of_le (by simp)
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  have hder := trkA2_hasFDerivAt_param_conv hg_cd hdiv_cont hdiv_cs y
  have hfun : (fun y : Pos => ∫ z : Pos, trkA2_div Q z * trkA2_newton φ a (y - z)) =
      trkA2_w φ a Q := by
    funext x
    exact (trkA2_w_apply φ a Q x).symm
  rw [hfun] at hder
  refine hder.congr_fderiv ?_
  ext v
  have hclm_cont : Continuous (fun z : Pos =>
      fderiv ℝ (trkA2_newton φ a) (y - z)) :=
    (hg_cd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
  have hclm_int : Integrable (fun z : Pos =>
      trkA2_div Q z • fderiv ℝ (trkA2_newton φ a) (y - z)) :=
    trkA2_integrable_smul_compact_generic (f := trkA2_div Q)
      (g := fun z : Pos => fderiv ℝ (trkA2_newton φ a) (y - z))
      hdiv_cont hdiv_cs hclm_cont
  rw [ContinuousLinearMap.integral_apply hclm_int]
  have hint_vec : Integrable (fun z : Pos =>
      trkA2_div Q z • trkA2_K φ a (y - z)) :=
    trkA2_integrable_smul_compact_generic (f := trkA2_div Q)
      (g := fun z : Pos => trkA2_K φ a (y - z))
      hdiv_cont hdiv_cs
      ((trkA2_K_contDiff hφ ha).continuous.comp (continuous_const.sub continuous_id))
  have hinner_int : Integrable (fun z : Pos =>
      trkA2_div Q z * inner ℝ (trkA2_K φ a (y - z)) v) := by
    have h := hint_vec.inner_const (𝕜 := ℝ) v
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [inner_smul_left, RCLike.conj_to_real]
  calc (∫ z : Pos, (trkA2_div Q z • fderiv ℝ (trkA2_newton φ a) (y - z)) v)
      = ∫ z : Pos, -(trkA2_div Q z * inner ℝ (trkA2_K φ a (y - z)) v) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change trkA2_div Q z * fderiv ℝ (trkA2_newton φ a) (y - z) v = _
        rw [trkA2_fderiv_newton hφ ha (y - z)]
        change trkA2_div Q z * (- inner ℝ (trkA2_K φ a (y - z)) v) =
          -(trkA2_div Q z * inner ℝ (trkA2_K φ a (y - z)) v)
        ring
    _ = - (∫ z : Pos, trkA2_div Q z * inner ℝ (trkA2_K φ a (y - z)) v) :=
        integral_neg _
    _ = - (∫ z : Pos, inner ℝ v (trkA2_div Q z • trkA2_K φ a (y - z))) := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [inner_smul_right, real_inner_comm]
    _ = - inner ℝ v (∫ z : Pos, trkA2_div Q z • trkA2_K φ a (y - z)) := by
        rw [integral_inner hint_vec v]
    _ = (- innerSL ℝ (trkA2_DKQ φ a Q y)) v := by
        rw [trkA2_DKQ_eq_conv_div hφ ha hQ hQs y]
        change - inner ℝ v (∫ z : Pos, trkA2_div Q z • trkA2_K φ a (y - z)) =
          - inner ℝ (∫ z : Pos, trkA2_div Q z • trkA2_K φ a (y - z)) v
        rw [real_inner_comm]

/-- Coordinate form of `fderiv w = -u`. -/
lemma trkA2_fderiv_w_coord {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (y : Pos) (i : Fin 3) :
    fderiv ℝ (trkA2_w φ a Q) y (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      - (trkA2_DKQ φ a Q y) i := by
  rw [(trkA2_w_hasFDerivAt hφ ha hQ hQs y).fderiv]
  change - inner ℝ (trkA2_DKQ φ a Q y) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
    - (trkA2_DKQ φ a Q y) i
  rw [EuclideanSpace.inner_basisFun_real]

/-- Coordinate `HasFDerivAt` for `u = DK_a * Q`. -/
lemma trkA2_DKQ_coord_hasFDerivAt {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (j : Fin 3) (x : Pos) :
    HasFDerivAt (fun w : Pos => (trkA2_DKQ φ a Q w) j)
      (∫ z : Pos, trkA2_div Q z •
        fderiv ℝ (fun w : Pos => (trkA2_K φ a w) j) (x - z)) x := by
  have hKj_cd : ContDiff ℝ 1 (fun w : Pos => (trkA2_K φ a w) j) :=
    (trkA2_coord j).contDiff.comp ((trkA2_K_contDiff hφ ha).of_le (by simp))
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  have hder := trkA2_hasFDerivAt_param_conv hKj_cd hdiv_cont hdiv_cs x
  have hfun : (fun w : Pos => ∫ z : Pos, trkA2_div Q z *
        (trkA2_K φ a (w - z)) j) = fun w : Pos => (trkA2_DKQ φ a Q w) j := by
    funext w
    rw [trkA2_DKQ_coord_apply hφ ha hQ hQs]
  rw [hfun] at hder
  exact hder

/-- Coordinate `u_i` has square-integrable value and derivative at `e_i`. -/
lemma trkA2_DKQ_coord_integrable_sq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Integrable (fun y : Pos => ((trkA2_DKQ φ a Q y) i) ^ 2) (volume : Measure Pos) := by
  have hcont : Continuous (fun y : Pos => (trkA2_DKQ φ a Q y) i) :=
    (trkA2_coord i).continuous.comp (trkA2_DKQ_continuous hφ ha hQ hQs)
  have hsq := trkA2_DKQ_integrable_sq hφ ha hQ hQs
  refine hsq.mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle : |(trkA2_DKQ φ a Q y) i| ≤ ‖trkA2_DKQ φ a Q y‖ := by
    have h := PiLp.norm_apply_le (trkA2_DKQ φ a Q y) i
    simpa [Real.norm_eq_abs] using h
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- The derivative `∂_i u_i` is continuous. -/
lemma trkA2_DKQ_coord_deriv_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Continuous (fun x : Pos => fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  let H : Pos → ℝ := fun w : Pos =>
    (fderiv ℝ (trkA2_K φ a) w (EuclideanSpace.basisFun (Fin 3) ℝ i)) i
  have hH_cont : Continuous H := by
    refine (trkA2_coord i).continuous.comp ?_
    exact ((trkA2_K_contDiff hφ ha).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  have hEq : (fun x : Pos => fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      MeasureTheory.convolution (trkA2_div Q) H
        (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure Pos) := by
    funext x
    rw [trkA2_fderiv_DKQ_coord hφ ha hQ hQs i x, MeasureTheory.convolution_mul]
  rw [hEq]
  exact HasCompactSupport.continuous_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Pos))
    hdiv_cs hdiv_cont hH_cont.locallyIntegrable

/-- Decay of `∂_i u_i` at infinity. -/
lemma trkA2_DKQ_coord_deriv_decay {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ x : Pos, R ≤ ‖x‖ →
      |fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ C * ‖x‖ ^ (-(2 : ℝ)) := by
  obtain ⟨C0, hC0, hDK⟩ := trkA2_DKernel_decay hφ ha
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  obtain ⟨Rq, hRqpos, hRq⟩ := trkA2_exists_support_radius hdiv_cs
  set R : ℝ := 2 * (Rq + 2 * a + 1) with hRdef
  have hRpos : 0 < R := by positivity
  set C : ℝ := 4 * C0 * ∫ z : Pos, ‖trkA2_div Q z‖ with hCdef
  have hC0' : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg (by norm_num) hC0) ?_
    exact integral_nonneg (fun z => norm_nonneg _)
  refine ⟨C, R, hC0', hRpos, fun x hx => ?_⟩
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hRpos hx
  have hlarge : Rq + 2 * a < ‖x‖ / 2 := by
    calc Rq + 2 * a < Rq + 2 * a + 1 := by linarith
      _ = R / 2 := by rw [hRdef]; ring
      _ ≤ ‖x‖ / 2 := by linarith
  have hderiv_eq : fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ∫ z : Pos, trkA2_div Q z *
        (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i := by
    rw [trkA2_fderiv_DKQ_coord hφ ha hQ hQs i x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← trkA2_DKernel_eq_fderiv hφ ha (x - z)
      (EuclideanSpace.basisFun (Fin 3) ℝ i)]
  have habs : |fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤
      ∫ z : Pos, |trkA2_div Q z *
        (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i| := by
    rw [hderiv_eq]
    exact abs_integral_le_integral_abs
  have hpoint : ∀ z : Pos, |trkA2_div Q z *
        (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i| ≤
      ‖trkA2_div Q z‖ * (4 * C0 * ‖x‖ ^ (-(2 : ℝ))) := by
    intro z
    by_cases hz : trkA2_div Q z = 0
    · simp [hz]
    · have hzle : ‖z‖ ≤ Rq := hRq z hz
      have hxz : ‖x‖ / 2 ≤ ‖x - z‖ := by
        have h1 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
          calc ‖x‖ = ‖(x - z) + z‖ := by rw [sub_add_cancel]
            _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
        linarith
      have hxz_a : 2 * a ≤ ‖x - z‖ := by
        have hRq0 : 0 ≤ Rq := le_of_lt hRqpos
        linarith
      have hD := hDK (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i) hxz_a
      have hcoord : |(trkA2_DKernel φ a (x - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) i| ≤
          ‖trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (trkA2_DKernel φ a (x - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) i
      have hbound : |(trkA2_DKernel φ a (x - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) i| ≤
          4 * C0 * ‖x‖ ^ (-(2 : ℝ)) := by
        have hpow : ‖x - z‖ ^ (-(2 : ℝ)) ≤ 4 * ‖x‖ ^ (-(2 : ℝ)) := by
          have h1 : ‖x - z‖ ^ (-(2 : ℝ)) ≤ (‖x‖ / 2) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hxz (by norm_num)
          rwa [trkA2_half_rpow_two ‖x‖ hxpos] at h1
        have hbasis : ‖EuclideanSpace.basisFun (Fin 3) ℝ i‖ = 1 := by simp
        calc |(trkA2_DKernel φ a (x - z)
              (EuclideanSpace.basisFun (Fin 3) ℝ i)) i|
            ≤ ‖trkA2_DKernel φ a (x - z)
                (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ := hcoord
          _ ≤ C0 * ‖x - z‖ ^ (-(2 : ℝ)) *
                ‖EuclideanSpace.basisFun (Fin 3) ℝ i‖ := hD
          _ = C0 * ‖x - z‖ ^ (-(2 : ℝ)) := by rw [hbasis, mul_one]
          _ ≤ C0 * (4 * ‖x‖ ^ (-(2 : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hpow hC0
          _ = 4 * C0 * ‖x‖ ^ (-(2 : ℝ)) := by ring
      rw [abs_mul]
      have hnorm : |trkA2_div Q z| = ‖trkA2_div Q z‖ := Real.norm_eq_abs _
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  have hcs_norm : HasCompactSupport (fun z : Pos => ‖trkA2_div Q z‖) :=
    hdiv_cs.comp_left (g := norm) (by simp)
  have hdiv_norm_int : Integrable (fun z : Pos => ‖trkA2_div Q z‖) :=
    hdiv_cont.norm.integrable_of_hasCompactSupport hcs_norm
  have hint_lhs : Integrable (fun z : Pos => |trkA2_div Q z *
      (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i|) := by
    have hcont : Continuous (fun z : Pos =>
        (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i) := by
      have hpair : Continuous (fun z : Pos =>
          (x - z, (EuclideanSpace.basisFun (Fin 3) ℝ i : Pos))) :=
        (continuous_const.sub continuous_id).prodMk continuous_const
      have heval : Continuous (fun z : Pos =>
          fderiv ℝ (trkA2_K φ a) (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
        ((trkA2_K_contDiff hφ ha).continuous_fderiv_apply (by simp)).comp hpair
      have heq : (fun z : Pos =>
          (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i) =
          fun z : Pos => (fderiv ℝ (trkA2_K φ a) (x - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) i := by
        funext z
        rw [trkA2_DKernel_eq_fderiv hφ ha]
      rw [heq]
      exact (trkA2_coord i).continuous.comp heval
    have hprod : Integrable (fun z : Pos => trkA2_div Q z *
        (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i) := by
      refine hdiv_cont.mul hcont |>.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hdiv_cs.isCompact ?_
      intro z hz
      by_contra hcon
      have h0 : trkA2_div Q z = 0 := image_eq_zero_of_notMem_tsupport hcon
      exact hz (by simp [h0])
    exact hprod.norm
  have hint_rhs : Integrable (fun z : Pos =>
      ‖trkA2_div Q z‖ * (4 * C0 * ‖x‖ ^ (-(2 : ℝ)))) :=
    hdiv_norm_int.mul_const _
  calc |fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)|
      ≤ ∫ z : Pos, |trkA2_div Q z *
          (trkA2_DKernel φ a (x - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) i| := habs
    _ ≤ ∫ z : Pos, ‖trkA2_div Q z‖ * (4 * C0 * ‖x‖ ^ (-(2 : ℝ))) :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = (∫ z : Pos, ‖trkA2_div Q z‖) * (4 * C0 * ‖x‖ ^ (-(2 : ℝ))) := by
        rw [integral_mul_const]
    _ = C * ‖x‖ ^ (-(2 : ℝ)) := by rw [hCdef]; ring

/-- The derivative `∂_i u_i` has square-integrable absolute value. -/
lemma trkA2_DKQ_coord_deriv_integrable_sq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Integrable (fun x : Pos => (fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) ^ 2) (volume : Measure Pos) := by
  obtain ⟨C, R, hC, hR, hdec⟩ := trkA2_DKQ_coord_deriv_decay hφ ha hQ hQs i
  have hcont := trkA2_DKQ_coord_deriv_continuous hφ ha hQ hQs i
  have hdec' : ∀ x : Pos, R ≤ ‖x‖ →
      ‖fderiv ℝ (fun y : Pos => (trkA2_DKQ φ a Q y) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ≤ C * ‖x‖ ^ (-(2 : ℝ)) := by
    intro x hx
    simpa [Real.norm_eq_abs] using hdec x hx
  have h := trkA2_integrable_sq_of_decay hcont hC hR hdec'
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

end VPFPChaos.Tracking.A2
