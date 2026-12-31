module

public import VPFPChaos.Tracking.A2.PotentialEstimate

/-!
# A2: convolution identities for the `L²` estimate

We identify the coordinate derivatives and divergences of the auxiliary convolutions
`R = φ_a * Q` and `u = DK_a * Q`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- A scalar multiple of a compactly supported continuous function times a continuous
normed-space-valued function is integrable. -/
lemma trkA2_integrable_smul_compact_generic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Pos → ℝ} {g : Pos → F}
    (hfc : Continuous f) (hfs : HasCompactSupport f) (hgc : Continuous g) :
    Integrable (fun z : Pos => f z • g z) := by
  have hcont : Continuous (fun z : Pos => f z • g z) := hfc.smul hgc
  refine trkA2_integrable_of_continuous_compactSupport hcont ?_
  refine HasCompactSupport.of_support_subset_isCompact hfs.isCompact ?_
  intro z hz
  by_contra hcon
  have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hcon
  exact hz (by simp [hfz])

/-- Coordinate of `R = φ_a * Q`. -/
lemma trkA2_R_coord_apply {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    {i : Fin 3} (y : Pos) :
    (trkA2_R φ a Q y) i =
      ∫ z : Pos, trkA2_phiA φ a (y - z) * Q z i := by
  have hcont : Continuous (fun z : Pos => trkA2_phiA φ a (y - z) • Q z) :=
    ((trkA2_phiA_contDiff hφ a).continuous.comp
      (continuous_const.sub continuous_id)).smul hQ.continuous
  have hcs : HasCompactSupport (fun z : Pos => trkA2_phiA φ a (y - z) • Q z) := by
    refine HasCompactSupport.of_support_subset_isCompact hQs.isCompact ?_
    intro z hz
    by_contra hcon
    have h0 : Q z = 0 := image_eq_zero_of_notMem_tsupport hcon
    exact hz (by simp [h0])
  have hint : Integrable (fun z : Pos => trkA2_phiA φ a (y - z) • Q z) :=
    trkA2_integrable_of_continuous_compactSupport hcont hcs
  have hcoord := (trkA2_coord i).integral_comp_comm hint
  calc (trkA2_R φ a Q y) i
      = (∫ z : Pos, trkA2_phiA φ a (y - z) • Q z) i := by rw [trkA2_R_apply]
    _ = trkA2_coord i (∫ z : Pos, trkA2_phiA φ a (y - z) • Q z) := rfl
    _ = ∫ z : Pos, trkA2_coord i (trkA2_phiA φ a (y - z) • Q z) := hcoord.symm
    _ = ∫ z : Pos, trkA2_phiA φ a (y - z) * Q z i := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp [trkA2_coord_apply]

/-- Coordinate of `u = DK_a * Q`. -/
lemma trkA2_DKQ_coord_apply {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    {i : Fin 3} (y : Pos) :
    (trkA2_DKQ φ a Q y) i =
      ∫ z : Pos, trkA2_div Q z * (trkA2_K φ a (y - z)) i := by
  rw [trkA2_DKQ_eq_conv_div hφ ha hQ hQs y]
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  have hint : Integrable (fun z : Pos => trkA2_div Q z • trkA2_K φ a (y - z)) :=
    trkA2_integrable_smul_compact_generic
      (f := trkA2_div Q) (g := fun z : Pos => trkA2_K φ a (y - z))
      hdiv_cont hdiv_cs
      ((trkA2_K_contDiff hφ ha).continuous.comp (continuous_const.sub continuous_id))
  have hcoord := (trkA2_coord i).integral_comp_comm hint
  calc (∫ z : Pos, trkA2_div Q z • trkA2_K φ a (y - z)) i
      = trkA2_coord i (∫ z : Pos, trkA2_div Q z • trkA2_K φ a (y - z)) := rfl
    _ = ∫ z : Pos, trkA2_coord i (trkA2_div Q z • trkA2_K φ a (y - z)) := hcoord.symm
    _ = ∫ z : Pos, trkA2_div Q z * (trkA2_K φ a (y - z)) i := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp [trkA2_coord_apply]

/-- Derivative of the `j`-th coordinate of `R = φ_a * Q` (first form, with `∂φ_a`). -/
lemma trkA2_fderiv_R_coord_phi {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (j : Fin 3) (y : Pos) :
    fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) j) y
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      ∫ z : Pos, Q z j * fderiv ℝ (trkA2_phiA φ a) (y - z)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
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
  rw [hder.fderiv]
  have hfd_cont : Continuous (fun z : Pos => fderiv ℝ (trkA2_phiA φ a) (y - z)) :=
    (hphi_cd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
  have hclm_cont : Continuous (fun z : Pos =>
      Q z j • fderiv ℝ (trkA2_phiA φ a) (y - z)) :=
    hqj_cont.smul hfd_cont
  have hclm_int : Integrable (fun z : Pos =>
      Q z j • fderiv ℝ (trkA2_phiA φ a) (y - z)) :=
    trkA2_integrable_smul_compact_generic (f := fun z : Pos => Q z j)
      (g := fun z : Pos => fderiv ℝ (trkA2_phiA φ a) (y - z))
      hqj_cont hqj_cs hfd_cont
  rw [ContinuousLinearMap.integral_apply hclm_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp

/-- Derivative of the `j`-th coordinate of `R = φ_a * Q` after integration by parts. -/
lemma trkA2_fderiv_R_coord {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (j : Fin 3) (y : Pos) :
    fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) j) y
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j) * trkA2_phiA φ a (y - z) := by
  rw [trkA2_fderiv_R_coord_phi hφ hQ hQs j y]
  let qj : Pos → ℝ := fun w : Pos => Q w j
  let G : Pos → ℝ := fun z : Pos => trkA2_phiA φ a (y - z)
  have hphi_cd : ContDiff ℝ 1 (trkA2_phiA φ a) :=
    (trkA2_phiA_contDiff hφ a).of_le (by simp)
  have hG_cd : ContDiff ℝ 1 G :=
    hphi_cd.comp (contDiff_const.sub contDiff_id)
  have hqj_cd : ContDiff ℝ 1 qj := trkA2_coord_contDiff hQ j
  have hqj_cont : Continuous qj := hqj_cd.continuous
  have hqj_cs : HasCompactSupport qj := trkA2_coord_hasCompactSupport hQs j
  have hGderiv : ∀ z : Pos, fderiv ℝ G z (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      - fderiv ℝ (trkA2_phiA φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
    intro z
    have hsub : HasFDerivAt (fun z : Pos => y - z)
        (-(ContinuousLinearMap.id ℝ Pos)) z := by
      simpa using ((hasFDerivAt_id z).const_sub y)
    have hcomp := (hphi_cd.differentiable one_ne_zero (y - z)).hasFDerivAt.comp z hsub
    have hfd : fderiv ℝ G z =
        (fderiv ℝ (trkA2_phiA φ a) (y - z)).comp (-(ContinuousLinearMap.id ℝ Pos)) :=
      hcomp.fderiv
    rw [hfd]
    simp
  have hderiv_qj_cont : Continuous (fun z : Pos => fderiv ℝ qj z
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    (hqj_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hderiv_qj_cs : HasCompactSupport (fun z : Pos => fderiv ℝ qj z
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    have h1 : HasCompactSupport (fun z : Pos => fderiv ℝ qj z) :=
      hqj_cs.fderiv (𝕜 := ℝ)
    exact h1.comp_left
      (g := fun L : Pos →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ j)) (by simp)
  have hGderiv_cont : Continuous (fun z : Pos => fderiv ℝ G z
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    (hG_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf'g_int : Integrable (fun z : Pos => fderiv ℝ qj z
      (EuclideanSpace.basisFun (Fin 3) ℝ j) * G z) :=
    trkA2_integrable_mul_compact hderiv_qj_cont hderiv_qj_cs hG_cd.continuous
  have hfg'_int : Integrable (fun z : Pos => qj z * fderiv ℝ G z
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    trkA2_integrable_mul_compact hqj_cont hqj_cs hGderiv_cont
  have hfg_int : Integrable (fun z : Pos => qj z * G z) :=
    trkA2_integrable_mul_compact hqj_cont hqj_cs hG_cd.continuous
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Pos)) (f := qj) (g := G)
    (v := EuclideanSpace.basisFun (Fin 3) ℝ j)
    hf'g_int hfg'_int hfg_int
    (fun x _ => hqj_cd.differentiable one_ne_zero x)
    (fun x _ => hG_cd.differentiable one_ne_zero x)
  calc (∫ z : Pos, Q z j * fderiv ℝ (trkA2_phiA φ a) (y - z)
        (EuclideanSpace.basisFun (Fin 3) ℝ j))
      = ∫ z : Pos, -(qj z * fderiv ℝ G z (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [hGderiv z]
        ring
    _ = - (∫ z : Pos, qj z * fderiv ℝ G z (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
        integral_neg _
    _ = - (- (∫ z : Pos, fderiv ℝ qj z (EuclideanSpace.basisFun (Fin 3) ℝ j) * G z)) := by
        rw [hibp]
    _ = ∫ z : Pos, fderiv ℝ qj z (EuclideanSpace.basisFun (Fin 3) ℝ j) * G z := neg_neg _
    _ = ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j) * trkA2_phiA φ a (y - z) := rfl

/-- `div (φ_a * Q) = φ_a * div Q`. -/
theorem trkA2_div_R {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    trkA2_div (trkA2_R φ a Q) = trkA2_phiDivQ φ a Q := by
  funext y
  unfold trkA2_div
  have hcoord : ∀ j : Fin 3,
      fderiv ℝ (fun w : Pos => (trkA2_R φ a Q w) j) y
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
          (EuclideanSpace.basisFun (Fin 3) ℝ j) * trkA2_phiA φ a (y - z) :=
    fun j => trkA2_fderiv_R_coord hφ hQ hQs j y
  simp_rw [hcoord]
  have hint_term : ∀ j : Fin 3, Integrable (fun z : Pos =>
      fderiv ℝ (fun w : Pos => Q w j) z (EuclideanSpace.basisFun (Fin 3) ℝ j) *
        trkA2_phiA φ a (y - z)) := by
    intro j
    have hqj_cs : HasCompactSupport (fun w : Pos => Q w j) :=
      trkA2_coord_hasCompactSupport hQs j
    have hder_cs : HasCompactSupport (fun z : Pos =>
        fderiv ℝ (fun w : Pos => Q w j) z (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
      have h1 : HasCompactSupport (fun z : Pos => fderiv ℝ (fun w : Pos => Q w j) z) :=
        hqj_cs.fderiv (𝕜 := ℝ)
      exact h1.comp_left
        (g := fun L : Pos →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ j)) (by simp)
    have hder_cont : Continuous (fun z : Pos =>
        fderiv ℝ (fun w : Pos => Q w j) z (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
      ((trkA2_coord_contDiff hQ j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hG_cont : Continuous (fun z : Pos => trkA2_phiA φ a (y - z)) :=
      (trkA2_phiA_contDiff hφ a).continuous.comp (continuous_const.sub continuous_id)
    exact trkA2_integrable_mul_compact hder_cont hder_cs hG_cont
  rw [show (∑ j : Fin 3, ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j) * trkA2_phiA φ a (y - z)) =
      ∫ z : Pos, ∑ j : Fin 3, fderiv ℝ (fun w : Pos => Q w j) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j) * trkA2_phiA φ a (y - z) from
      (integral_finsetSum _ (fun j _ => hint_term j)).symm]
  rw [trkA2_phiDivQ_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  unfold trkA2_div
  rw [Finset.sum_mul]

/-- Derivative of the `j`-th coordinate of `u = DK_a * Q`. -/
lemma trkA2_fderiv_DKQ_coord {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (j : Fin 3) (y : Pos) :
    fderiv ℝ (fun w : Pos => (trkA2_DKQ φ a Q w) j) y
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      ∫ z : Pos, trkA2_div Q z *
        (fderiv ℝ (trkA2_K φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) j := by
  have hKj_cd : ContDiff ℝ 1 (fun w : Pos => (trkA2_K φ a w) j) :=
    (trkA2_coord j).contDiff.comp ((trkA2_K_contDiff hφ ha).of_le (by simp))
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  have hder := trkA2_hasFDerivAt_param_conv hKj_cd hdiv_cont hdiv_cs y
  have hfun : (fun w : Pos => ∫ z : Pos, trkA2_div Q z *
        (trkA2_K φ a (w - z)) j) = fun w : Pos => (trkA2_DKQ φ a Q w) j := by
    funext w
    rw [trkA2_DKQ_coord_apply hφ ha hQ hQs]
  rw [hfun] at hder
  rw [hder.fderiv]
  have hclm_cont : Continuous (fun z : Pos =>
      fderiv ℝ (fun w : Pos => (trkA2_K φ a w) j) (y - z)) :=
    (hKj_cd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
  have hclm_int : Integrable (fun z : Pos =>
      trkA2_div Q z • fderiv ℝ (fun w : Pos => (trkA2_K φ a w) j) (y - z)) :=
    trkA2_integrable_smul_compact_generic (f := trkA2_div Q)
      (g := fun z : Pos => fderiv ℝ (fun w : Pos => (trkA2_K φ a w) j) (y - z))
      hdiv_cont hdiv_cs hclm_cont
  rw [ContinuousLinearMap.integral_apply hclm_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change trkA2_div Q z * (fderiv ℝ (fun w : Pos => (trkA2_K φ a w) j) (y - z)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
    trkA2_div Q z * ((fderiv ℝ (trkA2_K φ a) (y - z))
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) j
  rw [trkA2_coord_fderiv_K hφ ha (y - z) j]

/-- `div u = 4π φ_a * div Q` for `u = DK_a * Q`. -/
theorem trkA2_div_DKQ {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    trkA2_div (trkA2_DKQ φ a Q) =
      fun y : Pos => 4 * Real.pi * trkA2_phiDivQ φ a Q y := by
  funext y
  unfold trkA2_div
  simp_rw [trkA2_fderiv_DKQ_coord hφ ha hQ hQs]
  have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
  have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
  have hint_term : ∀ j : Fin 3, Integrable (fun z : Pos =>
      trkA2_div Q z * (fderiv ℝ (trkA2_K φ a) (y - z)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) j) := by
    intro j
    have hcont : Continuous (fun z : Pos =>
        (fderiv ℝ (trkA2_K φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) j) :=
      ((trkA2_coord j).continuous.comp
        (((trkA2_K_contDiff hφ ha).continuous_fderiv (by simp)).clm_apply
          continuous_const)).comp (continuous_const.sub continuous_id)
    exact trkA2_integrable_mul_compact hdiv_cont hdiv_cs hcont
  rw [show (∑ j : Fin 3, ∫ z : Pos, trkA2_div Q z *
        (fderiv ℝ (trkA2_K φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) j) =
      ∫ z : Pos, ∑ j : Fin 3, trkA2_div Q z *
        (fderiv ℝ (trkA2_K φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) j from
      (integral_finsetSum _ (fun j _ => hint_term j)).symm]
  rw [trkA2_phiDivQ_apply]
  have hsum : ∀ z : Pos, (∑ j : Fin 3, trkA2_div Q z *
      (fderiv ℝ (trkA2_K φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) j) =
      trkA2_div Q z * (4 * Real.pi * trkA2_phiA φ a (y - z)) := by
    intro z
    rw [← Finset.mul_sum]
    congr 1
    rw [← trkA2_div_K hφ ha (y - z)]
    unfold trkA2_div
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (trkA2_coord_fderiv_K hφ ha (y - z) j).symm
  simp_rw [hsum]
  rw [show (fun z : Pos => trkA2_div Q z * (4 * Real.pi * trkA2_phiA φ a (y - z))) =
      fun z : Pos => 4 * Real.pi * (trkA2_div Q z * trkA2_phiA φ a (y - z)) from by
    funext z; ring]
  rw [integral_const_mul]

end VPFPChaos.Tracking.A2
