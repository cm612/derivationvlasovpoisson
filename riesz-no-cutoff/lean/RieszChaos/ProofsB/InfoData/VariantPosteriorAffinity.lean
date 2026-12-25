module
public import RieszChaos.ProofsB.InfoData.VariantPosteriorTransportMeasure
public import RieszChaos.ProofsB.InfoData.VariantAffinityPullback

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

/-- Exact posterior affinity of the globally invertible variant transport,
using the common initial density and actual K_N reference density. -/
theorem w1_variant_posterior_affinity {M N ell : ℕ} {T t : ℝ}
    {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hN : 2≤N)
    (ht : t∈fixedTimeInterval T) (choice : FixedQChoice)
    (D : ParameterizedLaw ell) (η : ParameterSpace ell)
    (h₀ : D.f0 η=variantDatumProfile x N 0)
    (hq : D.qt N t η=fixedQ choice (variantDatumProfile x N) N t) :
    (posteriorPointwiseAffinity (le_refl N)
      (w1_variantFlowMod (ρ N) (variantDatumFlows x N)) D t η).toReal =
      variantDatumAffinity x N choice t := by
  let f := variantDatumProfile x N
  let S := variantDatumFlows x N
  let S' := w1_variantFlowMod (ρ N) S
  let μ := (volume : Measure (Config N))
  have ht0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hf0 : Measurable (f 0) := (hx.contDiff_time N hN 0 ht0).continuous.measurable
  have hfpos : ∀ z,0≤f 0 z := fun z=>(hx.positive N hN 0 ht0 z).le
  have hqm : Measurable (fixedQ choice f N t) := measurable_fixedQ choice (hx.contDiff_time N hN t ht).continuous.measurable
  have hqpos : ∀ z,0≤fixedQ choice f N t z := fixedQ_nonneg choice (fun z=>(hx.positive N hN t ht z).le)
  have hF := w1_variantFlowMod_density (hx.flows N hN) hf0 hfpos t
  have hF' := w1_transport_particleLaw_density (w1_variant_posterior_measure_flow (hx.flows N hN)) hf0 hfpos t
  have hQ := initialProductLaw_eq_withDensity_productDensity (N:=N) hqm hqpos
  have hmeasF : Measurable (fun Z=>ENNReal.ofReal (jointDensity S' (f 0) t Z)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold jointDensity
    exact Finset.measurable_prod _ fun i _=>hf0.comp ((measurable_pi_apply i).comp
      ((w1_variant_posterior_measure_flow (hx.flows N hN)).measurable (-t)))
  have hmeasQ : Measurable (fun Z=>ENNReal.ofReal (productDensity (fixedQ choice f N t) Z)) :=
    ENNReal.measurable_ofReal.comp (measurable_productDensity (N:=N) hqm)
  letI : SigmaFinite μ := sigmaFinite_volume_config N
  change (posteriorPointwiseAffinity (le_refl N) S' D t η).toReal=fixedAffinity N choice S f t
  unfold posteriorPointwiseAffinity posteriorF posteriorQ fixedAffinity rnAffinityReal rnAffinity
  rw [marginalLaw_self,h₀,hq,hF']
  rw [show fixedReferenceLaw choice f N t=initialProductLaw (fixedQ choice f N t) N from rfl,hQ]
  rw [hF,show productMeasure (oneParticleMeasure (fixedQ choice f N t)) N=initialProductLaw (fixedQ choice f N t) N from rfl,hQ]
  rw [measureAffinity_withDensity μ hmeasF hmeasQ
    (ae_of_all _ fun _=>ENNReal.ofReal_ne_top) (ae_of_all _ fun _=>ENNReal.ofReal_ne_top)]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity μ hmeasF,Measure.rnDeriv_withDensity μ hmeasQ] with Z hz hw
  rw [hz,hw]

end RieszChaos.ProofsB
