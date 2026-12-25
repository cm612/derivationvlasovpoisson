module

public import RieszChaos.ProofsB.InfoGram.ActiveFisherIntegrable
public import RieszChaos.ProofsB.VariantSub.AffinityMeasurable

/-! # Positive, jointly measurable pure posterior densities for finite phase data -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

theorem fixed_finite_reference_density {ell m N : ℕ} {T s a C : ℝ}
    (hT : 0≤T) (hs : s∈fixedTimeInterval T) (ha : 0<a) (hN : 0<N) (choice : FixedQChoice)
    (x : ParameterSpace ell → FixedDatumRaw)
    (hData : ∀ η,FixedDatumCore T (x η))
    (hm : ∀ t∈fixedTimeInterval T,Continuous (fun q : ParameterSpace ell × Phase=>fixedDatumProfile (x q.1) t q.2))
    (hD : PosteriorDerivativeBounds
      (⟨fun η=>fixedDatumProfile (x η) 0,fun n t η=>fixedQ choice (fixedDatumProfile (x η)) n t⟩ : ParameterizedLaw ell)
      a N s m C) :
    PosteriorDensityAssumptions
      (⟨fun η=>fixedDatumProfile (x η) 0,fun n t η=>fixedQ choice (fixedDatumProfile (x η)) n t⟩ : ParameterizedLaw ell) a N s := by
  have hd (t : ℝ) (ht : t∈fixedTimeInterval T) (η : ParameterSpace ell) :
      IsPositiveProbabilityDensity (fixedDatumProfile (x η) t) := by
    have hMass := (hData η).mass_one t ht
    refine ⟨(hData η).positive t ht,?_,hMass⟩
    by_contra h
    rw [integral_undef h] at hMass
    exact zero_ne_one hMass
  have hM (t : ℝ) (ht : t∈fixedTimeInterval T) : JointMeasurableOnDoubledBox (fun η=>fixedDatumProfile (x η) t) a :=
    (hm t ht).measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have h₀ : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (fixedDatumProfile (x η) 0) :=
    fun η _=>hd 0 ⟨le_rfl,hT⟩ η
  let q (η : ParameterSpace ell) := fixedQ choice (fixedDatumProfile (x η)) N s
  have hm₁ : JointMeasurableOnDoubledBox q a := by
    cases choice with
    | pure => exact hM s hs
    | mixture =>
      exact (measurable_const.mul (hM s hs)).add
        (measurable_const.mul (fixedW_measurable.comp measurable_snd))
  have h₁ : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (q η) := by
    intro η _
    have hp := hd s hs η
    refine ⟨?_,fixedQ_integrable choice hp.integrable,
      fixedQ_integral_one_of_mass choice hp.integrable hp.integral_eq_one fixedW_integral_one⟩
    cases choice with
    | pure => exact hp.positive
    | mixture =>
      intro z
      change 0<(1-(N:ℝ)⁻¹)*fixedDatumProfile (x η) s z+(N:ℝ)⁻¹*fixedW z
      exact add_pos_of_nonneg_of_pos (mul_nonneg (one_sub_inv_nat_nonneg N) (hp.positive z).le)
        (mul_pos (inv_pos.mpr (by exact_mod_cast hN)) (fixedW_pos z))
  exact ⟨h₀,h₁,hM 0 ⟨le_rfl,hT⟩,hm₁,
    infoGram_active_fisher_integrable ha _ (hM 0 ⟨le_rfl,hT⟩) hD.1 h₀,
    infoGram_active_fisher_integrable ha _ hm₁ hD.2 h₁⟩

end RieszChaos.ProofsB
