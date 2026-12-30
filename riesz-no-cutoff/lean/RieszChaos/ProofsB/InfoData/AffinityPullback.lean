module
public import RieszChaos.Information.FixedDefs
public import RieszChaos.Information.PosteriorMeasure
public import RieszChaos.ProofsB.InfoData.AffinityScalar

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

/-- A nonnegative measurable density of a probability measure
has integral one, with an honest integrable real density. -/
theorem w1_affinity_density_mass {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α→ℝ) (hg : Measurable g) (hn : ∀ x,0≤g x)
    [IsProbabilityMeasure (μ.withDensity (fun x=>ENNReal.ofReal (g x)))] :
    Integrable g μ ∧ ∫ x,g x ∂μ=1 := by
  have hlin : ∫⁻ x,ENNReal.ofReal (g x) ∂μ=1 := by
    rw [←setLIntegral_univ,←withDensity_apply _ MeasurableSet.univ]
    simp
  have hi : Integrable g μ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).2 (by rw [hlin]; exact ENNReal.one_lt_top)⟩
  exact ⟨hi,by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.aestronglyMeasurable,hlin]; simp⟩

/-- Express the fixed affinity in its original coordinates:
both densities are pulled back by the same volume-preserving Newton flow. -/
theorem w1_affinity_pullback {T : ℝ} (x : FixedDatumRaw) (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) (N : ℕ) (t : ℝ) (ht : t∈fixedTimeInterval T) :
    fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t =
      ∫ Z : Config N, Real.sqrt (productDensity (fixedDatumProfile x 0) Z *
        productDensity (fixedQ choice (fixedDatumProfile x) N t) (fixedDatumFlows x N t Z)) := by
  let f := fixedDatumProfile x
  let S := fixedDatumFlows x N
  let μ := (volume : Measure (Config N))
  let q := fixedQ choice f N t
  let dF := fun Z : Config N=>jointDensity (collisionFreeFlowModification S) (f 0) t Z
  let dQ := fun Z : Config N=>productDensity q Z
  have ht0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hf0 : Measurable (f 0) := (hx.contDiff_time 0 ht0).continuous.measurable
  have hq : Measurable q := by
    cases choice
    · exact (hx.contDiff_time t ht).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time t ht).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hfpos : ∀ z,0≤f 0 z := fun z=>(hx.positive 0 ht0 z).le
  have hqpos : ∀ z,0≤q z := fixedQ_nonneg choice (fun z=>(hx.positive t ht z).le)
  have hF : particleLaw S (f 0) t=μ.withDensity (fun Z=>ENNReal.ofReal (dF Z)) :=
    posterior_particleLaw_eq_withDensity_jointDensity_of_flow (hx.flows N) hf0 hfpos t
  have hQ : fixedReferenceLaw choice f N t=μ.withDensity (fun Z=>ENNReal.ofReal (dQ Z)) := by
    exact initialProductLaw_eq_withDensity_productDensity hq hqpos
  have hFm : Measurable dF := by
    unfold dF jointDensity
    exact Finset.measurable_prod _ fun i _=>hf0.comp ((measurable_pi_apply i).comp
      (measurable_collisionFreeFlowModification S (-t) ((hx.flows N).measurable (-t))))
  have hQm : Measurable dQ := Finset.measurable_prod _ fun i _=>hq.comp (measurable_pi_apply i)
  have hFn : ∀ Z,0≤dF Z := fun Z=>jointDensity_nonneg hfpos t Z
  have hQn : ∀ Z,0≤dQ Z := productDensity_nonneg hqpos
  haveI : SigmaFinite μ := sigmaFinite_volume_config N
  have hFD : (particleLaw S (f 0) t).rnDeriv μ =ᵐ[μ] fun Z=>ENNReal.ofReal (dF Z) := by
    rw [hF]
    exact Measure.rnDeriv_withDensity μ (show Measurable (fun Z=>ENNReal.ofReal (dF Z)) from ENNReal.measurable_ofReal.comp hFm)
  have hQD : (fixedReferenceLaw choice f N t).rnDeriv μ =ᵐ[μ] fun Z=>ENNReal.ofReal (dQ Z) := by
    rw [hQ]
    exact Measure.rnDeriv_withDensity μ (show Measurable (fun Z=>ENNReal.ofReal (dQ Z)) from ENNReal.measurable_ofReal.comp hQm)
  have H : fixedAffinity N choice S f t =
      (∫⁻ Z,ENNReal.ofReal (Real.sqrt (dF Z*dQ Z)) ∂μ).toReal := by
    unfold fixedAffinity rnAffinityReal rnAffinity
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hFD,hQD] with Z hf hq
    rw [hf,hq,ENNReal.toReal_ofReal (hFn Z),ENNReal.toReal_ofReal (hQn Z)]
  rw [H]
  let g := fun Z : Config N=>Real.sqrt (dF Z*dQ Z)
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp (hFm.mul hQm)
  change (∫⁻ Z,ENNReal.ofReal (g Z) ∂μ).toReal=_
  have hgm : Measurable (fun Z=>ENNReal.ofReal (g Z)) := ENNReal.measurable_ofReal.comp hg
  rw [← (hx.flows N).volume_preserving_global t |>.lintegral_comp hgm]
  have he : (fun Z=>g (S t Z)) =ᵐ[μ] fun Z=>Real.sqrt
      (productDensity (f 0) Z * productDensity q (S t Z)) := by
    filter_upwards [compl_mem_ae_iff.2 (volume_collisionSet_eq_zero N)] with Z hZ
    have hz : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
    have hi := (hx.flows N).flow_neg_apply t hz
    have ha := collisionFreeFlowModification_agree S (-t) ((hx.flows N).not_mem_collisionSet t hZ)
    change collisionFreeFlowModification S (-t) (S t Z)=S (-t) (S t Z) at ha
    change S (-t) (S t Z)=Z at hi
    simp only [g,dF,dQ,jointDensity,ha,hi,productDensity]
  change (∫⁻ Z,ENNReal.ofReal (g (S t Z)) ∂μ).toReal=_
  have he' : (fun Z=>ENNReal.ofReal (g (S t Z))) =ᵐ[μ] fun Z=>ENNReal.ofReal
      (Real.sqrt (productDensity (f 0) Z*productDensity q (S t Z))) := he.fun_comp ENNReal.ofReal
  rw [lintegral_congr_ae he']
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>Real.sqrt_nonneg _)
    (Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_prod _ fun i _=>hf0.comp (measurable_pi_apply i)).mul
        (hQm.comp ((hx.flows N).measurable t)))).aestronglyMeasurable).symm

end RieszChaos.ProofsB
