module
public import RieszChaos.Proofs.PosteriorLikelihoodMeasurable
public import RieszChaos.Proofs.PosteriorMaskedDensity

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem posteriorFullDensity_mass {ell N : ℕ} {S : ℝ→Config N→Config N} {D : ParameterizedLaw ell}
    {η : ParameterSpace ell} {t : ℝ} (hS : IsRieszParticleFlow 2 S)
    (hD : IsPositiveProbabilityDensity (D.f0 η)) (hm : Measurable (D.f0 η)) :
    (∫⁻ Z, posteriorFullDensity S D t η Z)=1 := by
  have hprob : IsProbabilityMeasure (oneParticleMeasure (D.f0 η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hD
  haveI : IsProbabilityMeasure (initialProductLaw (D.f0 η) N) := isProbabilityMeasure_initialProductLaw hprob
  haveI : IsProbabilityMeasure (particleLaw S (D.f0 η) t) := isProbabilityMeasure_particleLaw inferInstance S t
  have he : particleLaw S (D.f0 η) t = volume.withDensity (posteriorFullDensity S D t η) :=
    posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hm (fun z => (hD.positive z).le) t
  rw [←setLIntegral_univ,←withDensity_apply _ MeasurableSet.univ,←he,measure_univ]

theorem posteriorQDensity_mass {ell N k : ℕ} {D : ParameterizedLaw ell}
    {η : ParameterSpace ell} {t : ℝ}
    (hD : IsPositiveProbabilityDensity (D.qt N t η)) (hm : Measurable (D.qt N t η)) :
    (∫⁻ Y, posteriorQDensity D N k t η Y)=1 := by
  have hprob : IsProbabilityMeasure (oneParticleMeasure (D.qt N t η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hD
  haveI : IsProbabilityMeasure (posteriorQ D N k t η) := isProbabilityMeasure_posteriorQ hprob
  rw [←setLIntegral_univ,←withDensity_apply _ MeasurableSet.univ,←posteriorQ_eq_withDensity hm,measure_univ]

theorem posteriorFullDensity_bad_mass {ell N : ℕ} {S : ℝ→Config N→Config N} {D : ParameterizedLaw ell}
    {η : ParameterSpace ell} {t : ℝ} (hS : IsRieszParticleFlow 2 S)
    (hD : IsPositiveProbabilityDensity (D.f0 η)) (hm : Measurable (D.f0 η))
    (A : Set (Config N)) (hA : MeasurableSet A) :
    (∫⁻ Z in A, posteriorFullDensity S D t η Z)=particleLaw S (D.f0 η) t A := by
  exact (withDensity_apply _ hA).symm.trans (congrArg (fun μ : Measure (Config N) => μ A)
    (posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hm (fun z => (hD.positive z).le) t).symm)

theorem posteriorQDensity_bad_mass {ell N k : ℕ} {D : ParameterizedLaw ell}
    {η : ParameterSpace ell} {t : ℝ} (hm : Measurable (D.qt N t η))
    (A : Set (Config k)) (hA : MeasurableSet A) :
    (∫⁻ Y in A, posteriorQDensity D N k t η Y)=posteriorQ D N k t η A := by
  exact (withDensity_apply _ hA).symm.trans (congrArg (fun μ : Measure (Config k) => μ A)
    (posteriorQ_eq_withDensity hm).symm)

theorem split_lintegral {N k : ℕ} (hk : k≤N) (F : Config N→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ yz : Config k × Config (N-k), F ((configSplitEquiv hk).symm yz)
      ∂((volume : Measure (Config k)).prod (volume : Measure (Config (N-k)))))=∫⁻ X, F X := by
  exact (volume_measurePreserving_configSplitEquiv hk).symm.lintegral_comp_emb (configSplitEquiv hk).symm.measurableEmbedding F

theorem split_lintegral_restrict {N k : ℕ} (hk : k≤N) (F : Config N→ℝ≥0∞) (hF : Measurable F)
    (A : Set (Config N)) (hA : MeasurableSet A) :
    (∫⁻ yz in (configSplitEquiv hk).symm ⁻¹' A, F ((configSplitEquiv hk).symm yz)
      ∂((volume : Measure (Config k)).prod (volume : Measure (Config (N-k)))))=∫⁻ X in A, F X := by
  rw [←lintegral_indicator ((configSplitEquiv hk).symm.measurable hA),←lintegral_indicator hA]
  have he : ((configSplitEquiv hk).symm ⁻¹' A).indicator (fun yz => F ((configSplitEquiv hk).symm yz)) =
      fun yz => A.indicator F ((configSplitEquiv hk).symm yz) := by
    classical
    funext yz
    simp [indicator]
  rw [he,split_lintegral hk _ (hF.indicator hA)]

end RieszChaos.Proofs
