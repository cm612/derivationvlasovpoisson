module

public import RieszChaos.ProofsB.SoftReverse.SdkCen3
public import RieszChaos.Proofs.PulledBackContinuity

/-! # Joint continuity of `sdyW` in time and marks (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- Joint continuity of the velocity score on `[0,T] × Phase`. -/
lemma sdk_score_continuousOn {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) :
    ContinuousOn (fun p : ℝ × Phase => velocityScore g p.1 p.2)
      (softTimeInterval T ×ˢ (univ : Set Phase)) := by
  have hD' : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun z' : Phase => g p.1 z') p.2)
      (softTimeInterval T ×ˢ (univ : Set Phase)) :=
    rk_slice_fderiv_gen_continuousOn (F := fun p : ℝ × Phase => g p.1 p.2)
      (uniqueDiffOn_Icc hD.T_pos) hD.regularity.joint_contDiff
  have hinv : ContinuousOn (fun p : ℝ × Phase => (g p.1 p.2)⁻¹)
      (softTimeInterval T ×ˢ (univ : Set Phase)) :=
    (hD.regularity.joint_contDiff.continuousOn.inv₀ (fun p hp => (hD.pos p.1 hp.1 p.2).ne'))
  have hR : ContinuousOn (fun p : ℝ × Phase => rkVelRestr (fderiv ℝ (fun z' : Phase => g p.1 z') p.2))
      (softTimeInterval T ×ˢ (univ : Set Phase)) :=
    rkVelRestr.continuous.comp_continuousOn hD'
  have hT : ContinuousOn (fun p : ℝ × Phase =>
      rkTheta ((g p.1 p.2)⁻¹ • rkVelRestr (fderiv ℝ (fun z' : Phase => g p.1 z') p.2)))
      (softTimeInterval T ×ˢ (univ : Set Phase)) :=
    rkTheta.continuous.comp_continuousOn (hinv.smul hR)
  refine hT.congr fun p hp => ?_
  have hC1 : ContDiff ℝ 1 (g p.1) := (hD.regularity.slice_contDiff p.1 hp.1).of_le (by
    exact_mod_cast le_top)
  exact rk_velocityScore_eq hC1 (fun w => hD.pos p.1 hp.1 w) p.2

/-- Joint continuity of the regularised field on `[0,T] × Pos`. -/
lemma sdk_field_continuousOn {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField 2 χ d g p.1 p.2)
      (softTimeInterval T ×ˢ (univ : Set Pos)) := by
  have hint : ∀ t ∈ softTimeInterval T, Integrable (g t) (volume : Measure Phase) :=
    fun t ht => hD.classical.integrable t ht
  obtain ⟨W, C', hC0, hWint, hWb, -⟩ := sun_exists_spatialMajorant hD.regularity hint
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKc := pr_regKernel_continuous hα hD.cutoff hD.d_pos
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ d y‖ ≤ d ^ (-2 : ℝ) :=
    fun y => pr_regKernel_bound hα hD.cutoff hD.d_pos y
  have hρc := soft_spatialDensity_continuousOn hD.regularity
  unfold regularisedRieszField
  refine continuousOn_of_dominated (bound := fun y => W y * d ^ (-2 : ℝ)) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((sun_spatialDensity_continuous hD.regularity hp.1).smul
      (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hWb p.1 hp.1 y) (hKb _) (norm_nonneg _)
      ((abs_nonneg _).trans (hWb p.1 hp.1 y))
  · exact hWint.mul_const _
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity g p.1 y)
        (softTimeInterval T ×ˢ (univ : Set Pos)) :=
      hρc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hK : ContinuousOn (fun p : ℝ × Pos => regularisedKernel 2 χ d (p.2 - y))
        (softTimeInterval T ×ˢ (univ : Set Pos)) :=
      (hKc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hK

end RieszChaos.ProofsB
