module
public import RieszChaos.ProofsB.InfoData.VariantPosteriorAffinity

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

/-- The actual affinity is measurable as a function of a jointly
measurable family of initial/reference densities sharing one particle
flow. No time regularity outside the observation strip is needed. -/
theorem w1_variant_affinity_family_measurable {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {α ρ : ℝ} {χ : ℝ→ℝ} (S : ℝ → Config N → Config N)
    (hS : IsVariantRieszParticleFlow α ρ χ S)
    (f : Ω→ℝ→Phase→ℝ) (choice : FixedQChoice) (t : ℝ)
    (hf : Measurable (fun p : Ω×Phase=>f p.1 0 p.2))
    (hq : Measurable (fun p : Ω×Phase=>fixedQ choice (f p.1) N t p.2))
    (hp : ∀ ω z,0≤f ω 0 z)
    (hqp : ∀ ω z,0≤fixedQ choice (f ω) N t z) :
    Measurable (fun ω=>fixedAffinity N choice S (f ω) t) := by
  let μ := (volume : Measure (Config N))
  letI : SigmaFinite μ := sigmaFinite_volume_config N
  let S' := w1_variantFlowMod ρ S
  let a (ω : Ω) (Z : Config N) := jointDensity S' (f ω 0) t Z
  let b (ω : Ω) (Z : Config N) := productDensity (fixedQ choice (f ω) N t) Z
  have hS' := (w1_variant_posterior_measure_flow hS).measurable (-t)
  have ham : Measurable (fun p : Ω×Config N=>a p.1 p.2) := by
    unfold a jointDensity
    exact Finset.measurable_prod _ fun i _=>hf.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp (hS'.comp measurable_snd)))
  have hbm : Measurable (fun p : Ω×Config N=>b p.1 p.2) := by
    unfold b productDensity
    exact Finset.measurable_prod _ fun i _=>hq.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hFormula (ω : Ω) :
      fixedAffinity N choice S (f ω) t =
      (∫⁻ Z,ENNReal.ofReal (Real.sqrt (a ω Z*b ω Z)) ∂μ).toReal := by
    have hfm : Measurable (f ω 0) := hf.comp (measurable_const.prodMk measurable_id)
    have hqm : Measurable (fixedQ choice (f ω) N t) := hq.comp (measurable_const.prodMk measurable_id)
    have hF := w1_variantFlowMod_density hS hfm (hp ω) t
    have hQ : fixedReferenceLaw choice (f ω) N t=μ.withDensity (fun Z=>ENNReal.ofReal (b ω Z)) :=
      initialProductLaw_eq_withDensity_productDensity hqm (hqp ω)
    have hFD : (particleLaw S (f ω 0) t).rnDeriv μ=ᵐ[μ] fun Z=>ENNReal.ofReal (a ω Z) := by
      rw [hF]
      exact Measure.rnDeriv_withDensity μ (ENNReal.measurable_ofReal.comp (ham.comp (measurable_const.prodMk measurable_id)))
    have hQD : (fixedReferenceLaw choice (f ω) N t).rnDeriv μ=ᵐ[μ] fun Z=>ENNReal.ofReal (b ω Z) := by
      rw [hQ]
      exact Measure.rnDeriv_withDensity μ (ENNReal.measurable_ofReal.comp (hbm.comp (measurable_const.prodMk measurable_id)))
    unfold fixedAffinity rnAffinityReal rnAffinity
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hFD,hQD] with Z hz hw
    rw [hz,hw,ENNReal.toReal_ofReal (jointDensity_nonneg (hp ω) t Z),ENNReal.toReal_ofReal (productDensity_nonneg (hqp ω) Z)]
  have hm : Measurable (fun p : Ω×Config N=>ENNReal.ofReal (Real.sqrt (a p.1 p.2*b p.1 p.2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (ham.mul hbm))
  have hI : Measurable (fun ω=>(∫⁻ Z,ENNReal.ofReal (Real.sqrt (a ω Z*b ω Z)) ∂μ).toReal) :=
    ENNReal.measurable_toReal.comp (hm.lintegral_prod_right')
  convert hI using 1
  funext ω
  exact hFormula ω

end RieszChaos.ProofsB
