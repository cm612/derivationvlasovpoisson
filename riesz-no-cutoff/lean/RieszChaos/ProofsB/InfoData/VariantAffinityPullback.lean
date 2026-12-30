module
public import RieszChaos.ProofsB.InfoData.VariantFlowMod

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

/-- Exact affinity pullback by the globally invertible modification,
simultaneously for regular and singular variant flows. -/
theorem w1_variant_affinity_pullback {M N : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    {x : VariantDatumRaw} (hx : IsFiniteVariantDatum M T α ρ χ x)
    (hN : 2≤N) (choice : FixedQChoice) (t : ℝ) (ht : t∈fixedTimeInterval T) :
    variantDatumAffinity x N choice t =
      ∫ Z : Config N,Real.sqrt (productDensity (variantDatumProfile x N 0) Z *
        productDensity (fixedQ choice (variantDatumProfile x N) N t)
          (w1_variantFlowMod (ρ N) (variantDatumFlows x N) t Z)) := by
  let f := variantDatumProfile x N
  let S := variantDatumFlows x N
  let S' := w1_variantFlowMod (ρ N) S
  let μ := (volume : Measure (Config N))
  let q := fixedQ choice f N t
  let dF := fun Z : Config N=>jointDensity S' (f 0) t Z
  let dQ := fun Z : Config N=>productDensity q Z
  obtain ⟨hmS,hmjoint,hvol,hl,hr,hgood⟩ := w1_variantFlowMod_props (hx.flows N hN)
  have ht0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hf0 : Measurable (f 0) := (hx.contDiff_time N hN 0 ht0).continuous.measurable
  have hq : Measurable q := by
    cases choice
    · exact (hx.contDiff_time N hN t ht).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time N hN t ht).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hfpos : ∀ z,0≤f 0 z := fun z=>(hx.positive N hN 0 ht0 z).le
  have hqpos : ∀ z,0≤q z := fixedQ_nonneg choice (fun z=>(hx.positive N hN t ht z).le)
  have hF : particleLaw S (f 0) t=μ.withDensity (fun Z=>ENNReal.ofReal (dF Z)) :=
    w1_variantFlowMod_density (hx.flows N hN) hf0 hfpos t
  have hQ : fixedReferenceLaw choice f N t=μ.withDensity (fun Z=>ENNReal.ofReal (dQ Z)) :=
    initialProductLaw_eq_withDensity_productDensity hq hqpos
  have hFm : Measurable dF := by
    unfold dF jointDensity
    exact Finset.measurable_prod _ fun i _=>hf0.comp ((measurable_pi_apply i).comp (hmS (-t)))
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
  have H : variantDatumAffinity x N choice t=
      (∫⁻ Z,ENNReal.ofReal (Real.sqrt (dF Z*dQ Z)) ∂μ).toReal := by
    unfold variantDatumAffinity fixedAffinity rnAffinityReal rnAffinity
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hFD,hQD] with Z hf hq
    rw [hf,hq,ENNReal.toReal_ofReal (hFn Z),ENNReal.toReal_ofReal (hQn Z)]
  rw [H]
  let g := fun Z : Config N=>Real.sqrt (dF Z*dQ Z)
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp (hFm.mul hQm)
  change (∫⁻ Z,ENNReal.ofReal (g Z) ∂μ).toReal=_
  have hgm : Measurable (fun Z=>ENNReal.ofReal (g Z)) := ENNReal.measurable_ofReal.comp hg
  rw [←(hvol t).lintegral_comp hgm]
  have he (Z : Config N) : g (S' t Z)=Real.sqrt
      (productDensity (f 0) Z*productDensity q (S' t Z)) := by
    have hi : S' (-t) (S' t Z)=Z := hl t Z
    simp only [g,dF,dQ,jointDensity,hi,productDensity]
  change (∫⁻ Z,ENNReal.ofReal (g (S' t Z)) ∂μ).toReal=_
  simp_rw [he]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>Real.sqrt_nonneg _)
    (Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_prod _ fun i _=>hf0.comp (measurable_pi_apply i)).mul
        (hQm.comp (hmS t)))).aestronglyMeasurable).symm

end RieszChaos.ProofsB
