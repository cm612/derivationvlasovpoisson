module

public import RieszChaos.ProofsB.EcWDiscMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Joint measurability of the clamped likelihood along the
collision-frozen particle flow. -/
theorem varSup_ec_level (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) (N : ℕ) :
    Measurable (fun p : Config N × ℝ =>
      exactCoulombLambda ((EcS.ecsModSetup D).S N) f (ecwCl T p.2) p.1) := by
  have hf : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    D.base.limiting.regularity.joint_contDiff.continuousOn
  have hclamp : Continuous (fun p : ℝ × Phase => (ecwCl T p.1, p.2)) :=
    ((ecwCl_cont T).comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun p : ℝ × Phase => f (ecwCl T p.1) p.2) :=
    hf.comp_continuous hclamp (fun p => ⟨ecwCl_mem hTpos.le hT _, mem_univ _⟩)
  have h0 : ecwCl T 0 = 0 := ecwCl_eq ⟨le_rfl, hTpos.le⟩
  have hf0 : Measurable (f 0) := by
    have h := hc.measurable.comp
      (show Measurable (fun z : Phase => ((0 : ℝ), z)) from
        measurable_const.prodMk measurable_id)
    change Measurable (f (ecwCl T 0)) at h
    rwa [h0] at h
  have hflow : Measurable (fun p : Config N × ℝ =>
      (EcS.ecsModSetup D).S N (ecwCl T p.2) p.1) :=
    (EcS.ecs_measurable_uncurry_flowMod (D.flow N)).comp
      (show Measurable (fun p : Config N × ℝ => (ecwCl T p.2, p.1)) from
        ((ecwCl_cont T).measurable.comp measurable_snd).prodMk measurable_fst)
  unfold exactCoulombLambda pathLogRatio
  refine Finset.measurable_sum _ fun i _ => ?_
  have hz : Measurable (fun p : Config N × ℝ => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hw : Measurable (fun p : Config N × ℝ =>
      ((EcS.ecsModSetup D).S N (ecwCl T p.2) p.1) i) :=
    (measurable_pi_apply i).comp hflow
  have hfNow : Measurable (fun p : Config N × ℝ =>
      f (ecwCl T p.2) (((EcS.ecsModSetup D).S N (ecwCl T p.2) p.1) i)) :=
    hc.measurable.comp (measurable_snd.prodMk hw)
  exact (hf0.comp hz).log.sub hfNow.log

/-- Joint measurability of the clamped one-particle score-field term. -/
theorem varSup_ec_one (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {T : ℝ} (hTpos : 0 < T)
    (hT : T ≤ T0) (N : ℕ) (_hN : 1 ≤ N) :
    Measurable (fun p : ℝ × Config N =>
      exactCoulombOneParticleTerm D N (ecwCl T p.1) p.2) := by
  have hScore := soft_velocityScore_continuousOn D.base.limiting D.base.hT0
  have hField := soft_rieszField_continuousOn D.base.limiting
  have hS : Continuous (fun p : ℝ × Phase => velocityScore f (ecwCl T p.1) p.2) :=
    hScore.comp_continuous (((ecwCl_cont T).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨ecwCl_mem hTpos.le hT _, mem_univ _⟩)
  have hE : Continuous (fun p : ℝ × Phase => rieszField 2 f (ecwCl T p.1) (position p.2)) :=
    hField.comp_continuous
      (((ecwCl_cont T).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
      (fun p => ⟨ecwCl_mem hTpos.le hT _, mem_univ _⟩)
  unfold exactCoulombOneParticleTerm
  apply measurable_const.mul
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi : Continuous (fun p : ℝ × Config N => (p.1, p.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  exact ((hS.inner hE).comp hi).measurable

end RieszChaos.ProofsB
