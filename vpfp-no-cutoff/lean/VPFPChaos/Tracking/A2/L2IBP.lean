module

public import VPFPChaos.Tracking.A2.L2Young

/-!
# A2: integration by parts for `u = DK_a * Q` and `w = g_a * div Q`

We prove `∫ |u|² = 4π ∫ u · (φ_a * Q)` for smooth compactly supported `Q`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Continuity of a coordinate derivative of `R = φ_a * Q`. -/
lemma trkA2_fderiv_R_coord_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Continuous (fun x : Pos => fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) i) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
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
  exact HasCompactSupport.continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Pos))
    hg_cs ((trkA2_phiA_contDiff hφ a).continuous.locallyIntegrable) hg_cont

/-- Compact support of a coordinate derivative of `R = φ_a * Q`. -/
lemma trkA2_fderiv_R_coord_hasCompactSupport {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    HasCompactSupport (fun x : Pos => fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) i) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  let g : Pos → ℝ := fun z : Pos => fderiv ℝ (fun w : Pos => Q w i) z
    (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hqi_cs : HasCompactSupport (fun w : Pos => Q w i) :=
    trkA2_coord_hasCompactSupport hQs i
  have hg_cs : HasCompactSupport g := by
    have h1 : HasCompactSupport (fun z : Pos => fderiv ℝ (fun w : Pos => Q w i) z) :=
      hqi_cs.fderiv (𝕜 := ℝ)
    exact h1.comp_left
      (g := fun L : Pos →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) (by simp)
  have hEq : (fun x : Pos => fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      MeasureTheory.convolution (trkA2_phiA φ a) g
        (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure Pos) := by
    funext x
    rw [trkA2_fderiv_R_coord hφ hQ hQs i x, MeasureTheory.convolution_mul_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  rw [hEq]
  exact HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure Pos)) (trkA2_phiA_hasCompactSupport hφ ha) hg_cs

/-- Integrability of `w * ∂_i u_i`. -/
lemma trkA2_w_mul_deriv_DKQ_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Integrable (fun y : Pos => trkA2_w φ a Q y *
      fderiv ℝ (fun x : Pos => (trkA2_DKQ φ a Q x) i) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) (volume : Measure Pos) := by
  exact trkA2_integrable_mul_of_sq
    (trkA2_w_continuous hφ hQ hQs).aestronglyMeasurable
    (trkA2_DKQ_coord_deriv_continuous hφ ha hQ hQs i).aestronglyMeasurable
    (trkA2_w_integrable_sq hφ ha hQ hQs)
    (trkA2_DKQ_coord_deriv_integrable_sq hφ ha hQ hQs i)

/-- One coordinate of the first integration by parts. -/
lemma trkA2_ibp_coord_u {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) (i : Fin 3) :
    (∫ y : Pos, ((trkA2_DKQ φ a Q y) i) ^ 2) =
      ∫ y : Pos, trkA2_w φ a Q y *
        fderiv ℝ (fun x : Pos => (trkA2_DKQ φ a Q x) i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let ui : Pos → ℝ := fun y : Pos => (trkA2_DKQ φ a Q y) i
  have hui_cont : Continuous ui :=
    (trkA2_coord i).continuous.comp (trkA2_DKQ_continuous hφ ha hQ hQs)
  have hui_diff : ∀ x : Pos, DifferentiableAt ℝ ui x := fun x =>
    (trkA2_DKQ_coord_hasFDerivAt hφ ha hQ hQs i x).differentiableAt
  have hw_diff : ∀ x : Pos, DifferentiableAt ℝ (trkA2_w φ a Q) x := fun x =>
    (trkA2_w_hasFDerivAt hφ ha hQ hQs x).differentiableAt
  have hw_sq : Integrable (fun y : Pos => (trkA2_w φ a Q y) ^ 2) :=
    trkA2_w_integrable_sq hφ ha hQ hQs
  have hui_sq : Integrable (fun y : Pos => (ui y) ^ 2) :=
    trkA2_DKQ_coord_integrable_sq hφ ha hQ hQs i
  have hfun_neg : (fun y : Pos =>
      fderiv ℝ (trkA2_w φ a Q) y (EuclideanSpace.basisFun (Fin 3) ℝ i) * ui y) =
      fun y : Pos => -(ui y ^ 2) := by
    funext y
    rw [trkA2_fderiv_w_coord hφ ha hQ hQs y i]
    change - ui y * ui y = - (ui y ^ 2)
    ring
  have h_int1 : Integrable (fun y : Pos =>
      fderiv ℝ (trkA2_w φ a Q) y (EuclideanSpace.basisFun (Fin 3) ℝ i) * ui y) := by
    rw [hfun_neg]
    exact hui_sq.neg
  have h_int2 : Integrable (fun y : Pos => trkA2_w φ a Q y *
      fderiv ℝ ui y (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
    trkA2_w_mul_deriv_DKQ_integrable hφ ha hQ hQs i
  have h_int3 : Integrable (fun y : Pos => trkA2_w φ a Q y * ui y) :=
    trkA2_integrable_mul_of_sq
      (trkA2_w_continuous hφ hQ hQs).aestronglyMeasurable
      hui_cont.aestronglyMeasurable hw_sq hui_sq
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Pos)) (f := trkA2_w φ a Q) (g := ui)
    (v := EuclideanSpace.basisFun (Fin 3) ℝ i)
    h_int1 h_int2 h_int3
    (fun x _ => hw_diff x) (fun x _ => hui_diff x)
  have hcombine : (∫ y : Pos, ui y ^ 2) =
      ∫ y : Pos, trkA2_w φ a Q y *
        fderiv ℝ (fun x : Pos => (trkA2_DKQ φ a Q x) i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    have hneg : (∫ y : Pos, fderiv ℝ (trkA2_w φ a Q) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i) * ui y) =
        ∫ y : Pos, -(ui y ^ 2) := by
      rw [hfun_neg]
    rw [hibp, hneg, integral_neg, neg_neg]
  simpa [ui] using hcombine

/-- First integration by parts, summed over the coordinates. -/
lemma trkA2_energy_eq_w_div_eq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    (∫ y : Pos, ‖trkA2_DKQ φ a Q y‖ ^ 2) =
      4 * Real.pi * ∫ y : Pos, trkA2_w φ a Q y * trkA2_phiDivQ φ a Q y := by
  have hnorm_eq : ∀ y : Pos, ‖trkA2_DKQ φ a Q y‖ ^ 2 =
      ∑ i : Fin 3, ((trkA2_DKQ φ a Q y) i) ^ 2 := by
    intro y
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hcoord_int : ∀ i : Fin 3, Integrable (fun y : Pos =>
      ((trkA2_DKQ φ a Q y) i) ^ 2) (volume : Measure Pos) :=
    fun i => trkA2_DKQ_coord_integrable_sq hφ ha hQ hQs i
  have hterm_int : ∀ i : Fin 3, Integrable (fun y : Pos => trkA2_w φ a Q y *
      fderiv ℝ (fun x : Pos => (trkA2_DKQ φ a Q x) i) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) (volume : Measure Pos) :=
    fun i => trkA2_w_mul_deriv_DKQ_integrable hφ ha hQ hQs i
  calc (∫ y : Pos, ‖trkA2_DKQ φ a Q y‖ ^ 2)
      = ∫ y : Pos, ∑ i : Fin 3, ((trkA2_DKQ φ a Q y) i) ^ 2 := by
          simp_rw [hnorm_eq]
    _ = ∑ i : Fin 3, ∫ y : Pos, ((trkA2_DKQ φ a Q y) i) ^ 2 := by
          rw [integral_finsetSum _ (fun i _ => hcoord_int i)]
    _ = ∑ i : Fin 3, ∫ y : Pos, trkA2_w φ a Q y *
          fderiv ℝ (fun x : Pos => (trkA2_DKQ φ a Q x) i) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact trkA2_ibp_coord_u hφ ha hQ hQs i
    _ = ∫ y : Pos, ∑ i : Fin 3, trkA2_w φ a Q y *
          fderiv ℝ (fun x : Pos => (trkA2_DKQ φ a Q x) i) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
          rw [integral_finsetSum _ (fun i _ => hterm_int i)]
    _ = ∫ y : Pos, trkA2_w φ a Q y *
          (4 * Real.pi * trkA2_phiDivQ φ a Q y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          have hdivy : (∑ i : Fin 3, fderiv ℝ (fun x : Pos => (trkA2_DKQ φ a Q x) i) y
              (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
              4 * Real.pi * trkA2_phiDivQ φ a Q y := by
            have h := congrFun (trkA2_div_DKQ hφ ha hQ hQs) y
            simpa [trkA2_div] using h
          rw [← hdivy, Finset.mul_sum]
    _ = 4 * Real.pi * ∫ y : Pos, trkA2_w φ a Q y * trkA2_phiDivQ φ a Q y := by
          rw [show (fun y : Pos => trkA2_w φ a Q y *
              (4 * Real.pi * trkA2_phiDivQ φ a Q y)) =
            fun y : Pos => 4 * Real.pi *
              (trkA2_w φ a Q y * trkA2_phiDivQ φ a Q y) from by
              funext y; ring]
          rw [integral_const_mul]

/-- Integrability of `w * ∂_i R_i`. -/
lemma trkA2_w_mul_fderiv_R_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Integrable (fun y : Pos => trkA2_w φ a Q y *
      fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) (volume : Measure Pos) := by
  have hw_cont : Continuous (trkA2_w φ a Q) := trkA2_w_continuous hφ hQ hQs
  have hdRi_cont := trkA2_fderiv_R_coord_continuous hφ ha hQ hQs i
  have hdRi_cs := trkA2_fderiv_R_coord_hasCompactSupport hφ ha hQ hQs i
  have h := trkA2_integrable_mul_compact hdRi_cont hdRi_cs hw_cont
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  ring

/-- Integrability of `u_i * R_i`. -/
lemma trkA2_DKQ_mul_R_coord_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (i : Fin 3) :
    Integrable (fun y : Pos => (trkA2_DKQ φ a Q y) i * (trkA2_R φ a Q y) i)
      (volume : Measure Pos) := by
  have hR_cont : Continuous (trkA2_R φ a Q) := trkA2_R_continuous hφ hQ hQs
  have hRi_cont : Continuous (fun y : Pos => (trkA2_R φ a Q y) i) :=
    (trkA2_coord i).continuous.comp hR_cont
  have hRi_cs : HasCompactSupport (fun y : Pos => (trkA2_R φ a Q y) i) :=
    trkA2_coord_hasCompactSupport (trkA2_R_hasCompactSupport hφ ha hQs) i
  have hui_cont : Continuous (fun y : Pos => (trkA2_DKQ φ a Q y) i) :=
    (trkA2_coord i).continuous.comp (trkA2_DKQ_continuous hφ ha hQ hQs)
  have h := trkA2_integrable_mul_compact hRi_cont hRi_cs hui_cont
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  ring

/-- One coordinate of the second integration by parts. -/
lemma trkA2_ibp_coord_R {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) (i : Fin 3) :
    (∫ y : Pos, trkA2_w φ a Q y *
        fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      ∫ y : Pos, (trkA2_DKQ φ a Q y) i * (trkA2_R φ a Q y) i := by
  let Ri : Pos → ℝ := fun y : Pos => (trkA2_R φ a Q y) i
  let ui : Pos → ℝ := fun y : Pos => (trkA2_DKQ φ a Q y) i
  have hw_cont : Continuous (trkA2_w φ a Q) := trkA2_w_continuous hφ hQ hQs
  have hw_diff : ∀ x : Pos, DifferentiableAt ℝ (trkA2_w φ a Q) x := fun x =>
    (trkA2_w_hasFDerivAt hφ ha hQ hQs x).differentiableAt
  have hRi_diff : ∀ x : Pos, DifferentiableAt ℝ Ri x := fun x =>
    (trkA2_R_coord_hasFDerivAt hφ hQ hQs i x).differentiableAt
  have huiRi_int : Integrable (fun y : Pos => ui y * Ri y) :=
    trkA2_DKQ_mul_R_coord_integrable hφ ha hQ hQs i
  have hfun_neg : (fun y : Pos =>
      fderiv ℝ (trkA2_w φ a Q) y (EuclideanSpace.basisFun (Fin 3) ℝ i) * Ri y) =
      fun y : Pos => -(ui y * Ri y) := by
    funext y
    rw [trkA2_fderiv_w_coord hφ ha hQ hQs y i]
    change - ui y * Ri y = -(ui y * Ri y)
    ring
  have h_int1 : Integrable (fun y : Pos =>
      fderiv ℝ (trkA2_w φ a Q) y (EuclideanSpace.basisFun (Fin 3) ℝ i) * Ri y) := by
    rw [hfun_neg]
    exact huiRi_int.neg
  have h_int2 : Integrable (fun y : Pos => trkA2_w φ a Q y *
      fderiv ℝ Ri y (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
    dsimp only [Ri]
    exact trkA2_w_mul_fderiv_R_integrable hφ ha hQ hQs i
  have hRi_cont : Continuous Ri :=
    (trkA2_coord i).continuous.comp (trkA2_R_continuous hφ hQ hQs)
  have hRi_cs : HasCompactSupport Ri :=
    trkA2_coord_hasCompactSupport (trkA2_R_hasCompactSupport hφ ha hQs) i
  have h_int3 : Integrable (fun y : Pos => trkA2_w φ a Q y * Ri y) := by
    have h := trkA2_integrable_mul_compact hRi_cont hRi_cs hw_cont
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    ring
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Pos)) (f := trkA2_w φ a Q) (g := Ri)
    (v := EuclideanSpace.basisFun (Fin 3) ℝ i)
    h_int1 h_int2 h_int3
    (fun x _ => hw_diff x) (fun x _ => hRi_diff x)
  have hneg : (∫ y : Pos, fderiv ℝ (trkA2_w φ a Q) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i) * Ri y) =
      ∫ y : Pos, -(ui y * Ri y) := by
    rw [hfun_neg]
  have hres : (∫ y : Pos, trkA2_w φ a Q y *
      fderiv ℝ Ri y (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      ∫ y : Pos, ui y * Ri y := by
    rw [hibp, hneg, integral_neg, neg_neg]
  simpa [ui, Ri] using hres

/-- Second integration by parts: `∫ w * v = ∫ u · R`. -/
theorem trkA2_w_phiDivQ_eq_inner {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    (∫ y : Pos, trkA2_w φ a Q y * trkA2_phiDivQ φ a Q y) =
      ∫ y : Pos, inner ℝ (trkA2_DKQ φ a Q y) (trkA2_R φ a Q y) := by
  have hterm_int : ∀ i : Fin 3, Integrable (fun y : Pos => trkA2_w φ a Q y *
      fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) (volume : Measure Pos) :=
    fun i => trkA2_w_mul_fderiv_R_integrable hφ ha hQ hQs i
  have huiRi_int : ∀ i : Fin 3, Integrable (fun y : Pos =>
      (trkA2_DKQ φ a Q y) i * (trkA2_R φ a Q y) i) (volume : Measure Pos) :=
    fun i => trkA2_DKQ_mul_R_coord_integrable hφ ha hQ hQs i
  have hsum_w : (∫ y : Pos, trkA2_w φ a Q y * trkA2_phiDivQ φ a Q y) =
      ∫ y : Pos, ∑ i : Fin 3, trkA2_w φ a Q y *
        fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hdivy : (∑ i : Fin 3, fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
        trkA2_phiDivQ φ a Q y := by
      have h := congrFun (trkA2_div_R (a := a) hφ hQ hQs) y
      simpa [trkA2_div] using h
    dsimp only
    rw [← hdivy, Finset.mul_sum]
  have hsum_sum : (∫ y : Pos, ∑ i : Fin 3, trkA2_w φ a Q y *
        fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      ∑ i : Fin 3, ∫ y : Pos, trkA2_w φ a Q y *
        fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
    integral_finsetSum _ (fun i _ => hterm_int i)
  have hsum_inner : (∑ i : Fin 3, ∫ y : Pos, (trkA2_DKQ φ a Q y) i *
        (trkA2_R φ a Q y) i) =
      ∫ y : Pos, inner ℝ (trkA2_DKQ φ a Q y) (trkA2_R φ a Q y) := by
    rw [← integral_finsetSum _ (fun i _ => huiRi_int i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  calc (∫ y : Pos, trkA2_w φ a Q y * trkA2_phiDivQ φ a Q y)
      = ∫ y : Pos, ∑ i : Fin 3, trkA2_w φ a Q y *
          fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i) := hsum_w
    _ = ∑ i : Fin 3, ∫ y : Pos, trkA2_w φ a Q y *
          fderiv ℝ (fun x : Pos => (trkA2_R φ a Q x) i) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i) := hsum_sum
    _ = ∑ i : Fin 3, ∫ y : Pos, (trkA2_DKQ φ a Q y) i *
          (trkA2_R φ a Q y) i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact trkA2_ibp_coord_R hφ ha hQ hQs i
    _ = ∫ y : Pos, inner ℝ (trkA2_DKQ φ a Q y) (trkA2_R φ a Q y) := hsum_inner

end VPFPChaos.Tracking.A2
