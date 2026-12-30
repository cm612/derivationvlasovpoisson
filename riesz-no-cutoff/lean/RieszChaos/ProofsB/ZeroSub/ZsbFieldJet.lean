module

public import RieszChaos.ProofsB.ZeroSub.ZsbJetChain

public import RieszChaos.ProofsB.ZeroSub.ZsbMajor
public import RieszChaos.ProofsB.ZeroSub.ZsbVelocity

/-! # Regularised single-row kernels with separately specified transport

Adapted from the positive centring and regularised kernel proofs using
only the slice and frame properties. Constants here are for a fixed row.
-/
@[expose] public section

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zsb_rk_field_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun y : Pos => regularisedRieszField α χ R f t y)
      (rkFieldDeriv α χ R f t x) x := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hρc : Continuous (spatialDensity f t) := zsb_spatialDensity_continuous hbase ht
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    zsb_pr_spatialDensity_integrable hbase ht
  have hKc : Continuous (regularisedKernel α χ R) := hK.continuous
  have hKb := pr_regKernel_bound hα hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel α χ R)) :=
    hK.continuous_fderiv one_ne_zero
  have hKd : ∀ w : Pos, HasFDerivAt (regularisedKernel α χ R)
      (fderiv ℝ (regularisedKernel α χ R) w) w := fun w =>
    ((hK.differentiable (by norm_num)) w).hasFDerivAt
  unfold rkFieldDeriv regularisedRieszField
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x y => spatialDensity f t y • regularisedKernel α χ R (x - y))
    (F' := fun x y => spatialDensity f t y • fderiv ℝ (regularisedKernel α χ R) (x - y))
    (x₀ := x) (s := univ) (bound := fun y => D * ‖spatialDensity f t y‖)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_)
  · exact Filter.Eventually.of_forall fun x' =>
      ((hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  · refine Integrable.mono' (hρI.norm.mul_const (R ^ (-α))) ?_ ?_
    · exact (hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
  · exact (hρc.smul (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    rw [norm_smul, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
  · exact hρI.norm.const_mul D
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    have hsub : HasFDerivAt (fun w : Pos => w - y) (ContinuousLinearMap.id ℝ Pos) x' :=
      (hasFDerivAt_id x').sub_const y
    have h1 := HasFDerivAt.comp x' (g := regularisedKernel α χ R)
      (f := fun w : Pos => w - y) (hKd ((fun w : Pos => w - y) x')) hsub
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul (spatialDensity f t y)

theorem zsb_rk_field_fderiv_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Pos, ‖rkFieldDeriv α χ R f t x‖ ≤ D := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    zsb_pr_spatialDensity_integrable hbase ht
  have hρ0 : ∀ y, 0 ≤ spatialDensity f t y := fun y => zsb_pr_spatialDensity_nonneg hbase ht y
  refine ⟨D, hD0, fun x => ?_⟩
  unfold rkFieldDeriv
  have hint := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel α χ R) (x - y))
    (g := fun y => D * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD (x - y)) (hρ0 y))
  rw [integral_const_mul, zsb_pr_spatialDensity_integral hbase ht, mul_one] at hint
  exact hint

theorem zsb_rk_field_fderiv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => rkFieldDeriv α χ R f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := zsb_exists_spatialMajorant hbase
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel α χ R)) :=
    hK.continuous_fderiv one_ne_zero
  unfold rkFieldDeriv
  refine continuousOn_of_dominated (bound := fun y => D * W y) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((zsb_spatialDensity_continuous hbase hp.1).smul
      (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, mul_comm D]
    have h1 : ‖spatialDensity f p.1 y‖ ≤ W y := by
      rw [Real.norm_eq_abs]
      exact hWb p.1 hp.1 y
    exact mul_le_mul h1 (hD _) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact hWint.const_mul D
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      (zsb_spatialDensity_continuousOn hbase).comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hDK : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (regularisedKernel α χ R) (p.2 - y))
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      (hDc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hDK

theorem zsb_rk_rkDg_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (hD : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)))
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)))
    (v : Phase × Phase) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDg α χ R f P.1 P.2 v)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hpos : ∀ p : ℝ × Phase, p ∈ profileTimeInterval T ×ˢ (univ : Set Phase) → 0 < f p.1 p.2 :=
    fun p hp => hbase.positive p.1 hp.1 p.2
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  -- the map `P ↦ (P.1, P.2.1)` into the time-phase domain
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hfc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hbase.contDiffOn.continuousOn
  have hψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => velocityScore f P.1 P.2.1)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (zsb_pr_score_continuousOn hbase).comp hcont1 hmap1
  have hDψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkScoreDeriv f P.1 P.2.1)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have h : ContinuousOn (fun p : ℝ × Phase => rkScoreDeriv f p.1 p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      rk_scoreDeriv_continuousOn hpos hfc hD hD2
    have hc := ContinuousOn.comp (g := fun p : ℝ × Phase => rkScoreDeriv f p.1 p.2)
      (f := fun P : ℝ × (Phase × Phase) => (P.1, P.2.1)) h hcont1 hmap1
    exact hc
  have hfd : Continuous (fderiv ℝ (regularisedKernel α χ R)) := hK.continuous_fderiv (by norm_num)
  have hdiff1 : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1 - P.2.2.1) := by fun_prop
  have hdiff1' : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1) := by fun_prop
  have hG : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkG α χ R f P.1 P.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have h1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedKernel α χ R
        (P.2.1.1 - P.2.2.1)) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      (hK.continuous.comp hdiff1).continuousOn
    have h2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedRieszField α χ R f P.1
        P.2.1.1) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      (zsb_rb_regField_continuousOn hα hbase hχ hR).comp
        (continuous_fst.prodMk hdiff1').continuousOn hmap2
    exact h1.sub h2
  have hDG : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDG α χ R f P.1 P.2 v)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have h3 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
        fderiv ℝ (regularisedKernel α χ R) (P.2.1.1 - P.2.2.1) (v.1.1 - v.2.1))
        (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      (hfd.comp hdiff1).continuousOn.clm_apply continuousOn_const
    have h4 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
        rkFieldDeriv α χ R f P.1 P.2.1.1 v.1.1) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      ((zsb_rk_field_fderiv_continuousOn hα hbase hχ hR).comp
        (continuous_fst.prodMk hdiff1').continuousOn hmap2).clm_apply continuousOn_const
    exact (h3.sub h4).congr (fun P _ => rk_rkDG_apply α χ R f P.1 P.2 v)
  have hA : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      ⟪rkScoreDeriv f P.1 P.2.1 v.1, rkG α χ R f P.1 P.2⟫_ℝ)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (hDψ.clm_apply continuousOn_const).inner hG
  have hB : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      ⟪velocityScore f P.1 P.2.1, rkDG α χ R f P.1 P.2 v⟫_ℝ)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    hψ.inner hDG
  exact (hA.add hB).congr (fun P _ => rk_rkDg_apply α χ R f P.1 P.2 v)

theorem zsb_rk_flow_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : ZsbRowFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun w : Phase => Φ t 0 w) := by
  have hw : ContDiffOn ℝ 1 (fun w : Phase => (t, w)) (univ : Set Phase) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := (Classical.choose_spec hframe.flow).contDiffOn.comp hw (fun w _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h

theorem zsb_rk_flow_fderiv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : ZsbSlice α T f) (hframe : ZsbRowFrame α T f Φ) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ p.1 0 w) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
  rk_slice_fderiv_gen_continuousOn (F := fun p : ℝ × Phase => Φ p.1 0 p.2)
    (uniqueDiffOn_Icc (by linarith [hbase.hT])) (Classical.choose_spec hframe.flow).contDiffOn

#print axioms zsb_rk_field_hasFDerivAt
#print axioms zsb_rk_field_fderiv_norm_le
#print axioms zsb_rk_field_fderiv_continuousOn
#print axioms zsb_rk_rkDg_continuousOn
#print axioms zsb_rk_flow_contDiff
#print axioms zsb_rk_flow_fderiv_continuousOn

end RieszChaos.ProofsB
