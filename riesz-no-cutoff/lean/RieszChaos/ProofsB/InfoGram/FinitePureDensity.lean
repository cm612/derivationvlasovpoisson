module

public import RieszChaos.ProofsB.InfoGram.ActiveFisherIntegrable
public import RieszChaos.ProofsB.VariantSub.AffinityMeasurable

/-! # Positive, jointly measurable pure posterior densities for finite phase data -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

theorem fixed_finite_pure_density {ell m N : ℕ} {T s a C : ℝ}
    (hT : 0≤T) (hs : s∈fixedTimeInterval T) (ha : 0<a)
    (x : ParameterSpace ell → FixedDatumRaw)
    (hData : ∀ η,FixedDatumCore T (x η))
    (hm : ∀ t,Continuous (fun q : ParameterSpace ell × Phase=>fixedDatumProfile (x q.1) t q.2))
    (hD : PosteriorDerivativeBounds
      (⟨fun η=>fixedDatumProfile (x η) 0,fun _ t η=>fixedDatumProfile (x η) t⟩ : ParameterizedLaw ell)
      a N s m C) :
    PosteriorDensityAssumptions
      (⟨fun η=>fixedDatumProfile (x η) 0,fun _ t η=>fixedDatumProfile (x η) t⟩ : ParameterizedLaw ell) a N s := by
  have hd (t : ℝ) (ht : t∈fixedTimeInterval T) (η : ParameterSpace ell) :
      IsPositiveProbabilityDensity (fixedDatumProfile (x η) t) := by
    have hMass := (hData η).mass_one t ht
    refine ⟨(hData η).positive t ht,?_,hMass⟩
    by_contra h
    rw [integral_undef h] at hMass
    exact zero_ne_one hMass
  have hM (t : ℝ) : JointMeasurableOnDoubledBox (fun η=>fixedDatumProfile (x η) t) a :=
    (hm t).measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have h₀ : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (fixedDatumProfile (x η) 0) :=
    fun η _=>hd 0 ⟨le_rfl,hT⟩ η
  have h₁ : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (fixedDatumProfile (x η) s) :=
    fun η _=>hd s hs η
  exact ⟨h₀,h₁,hM 0,hM s,
    infoGram_active_fisher_integrable ha _ (hM 0) hD.1 h₀,
    infoGram_active_fisher_integrable ha _ (hM s) hD.2 h₁⟩

end RieszChaos.ProofsB
