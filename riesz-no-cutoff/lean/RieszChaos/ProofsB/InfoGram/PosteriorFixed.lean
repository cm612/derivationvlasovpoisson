module

public import RieszChaos.ProofsB.InfoGram.FixedEvent

/-! # Full posterior affinity is the fixed-datum affinity -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

/-- The sum-law and volume definitions agree for finite densities. -/
theorem infoGram_affinity_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {g q : α → ℝ≥0∞} (hg : Measurable g) (hq : Measurable q)
    (hg₀ : ∀ᵐ z ∂μ, g z ≠ ⊤) (hq₀ : ∀ᵐ z ∂μ, q z ≠ ⊤) :
    measureAffinity (μ.withDensity g) (μ.withDensity q) =
      rnAffinity μ (μ.withDensity g) (μ.withDensity q) := by
  rw [measureAffinity_withDensity μ hg hq hg₀ hq₀]
  unfold rnAffinity
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity μ hg, Measure.rnDeriv_withDensity μ hq] with z hgz hqz
  rw [hgz,hqz]

/-- Exact conversion for the posterior step with all labels retained. -/
theorem infoGram_posterior_pointwise_fixed {M N ell : ℕ} {T t : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum M T x) (ht : t ∈ fixedTimeInterval T)
    (choice : FixedQChoice) (D : ParameterizedLaw ell) (η : ParameterSpace ell)
    (h₀ : D.f0 η = fixedDatumProfile x 0)
    (hq : D.qt N t η = fixedQ choice (fixedDatumProfile x) N t) :
    (posteriorPointwiseAffinity (le_refl N) (fixedDatumFlows x N) D t η).toReal =
      fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t := by
  let S := fixedDatumFlows x N
  let f := fixedDatumProfile x
  change (posteriorPointwiseAffinity (le_refl N) S D t η).toReal = fixedAffinity N choice S f t
  unfold posteriorPointwiseAffinity posteriorF posteriorQ fixedAffinity rnAffinityReal
  rw [marginalLaw_self, h₀, hq]
  change (measureAffinity (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)).toReal = _
  have hfin : Measurable (f 0) := by
    change Measurable (fixedDatumProfile x 0)
    rw [hx.initial_eq]
    exact hx.contDiff_initial.continuous.measurable
  have hnn : ∀ z, 0 ≤ f 0 z := by
    intro z
    change 0 ≤ fixedDatumProfile x 0 z
    rw [hx.initial_eq]
    exact hx.initial_nonneg z
  have hft : Measurable (f t) := (hx.contDiff_time t ht).continuous.measurable
  have hF := posterior_particleLaw_eq_withDensity_jointDensity_of_flow (hx.flows N) hfin hnn t
  have hQ := fixedReferenceLaw_eq_withDensity_productDensity choice f N t hft
    (fun z => (hx.positive t ht z).le)
  change particleLaw S (f 0) t = _ at hF
  rw [hF,hQ]
  apply congrArg ENNReal.toReal
  letI : SigmaFinite (volume : Measure (Config N)) := sigmaFinite_volume_config N
  apply infoGram_affinity_withDensity
  · apply ENNReal.measurable_ofReal.comp
    unfold jointDensity
    exact Finset.measurable_prod _ fun i _ =>
      hfin.comp ((measurable_pi_apply i).comp
        ((collisionFreeFlowModification_isRieszParticleFlow (hx.flows N)).measurable (-t)))
  · exact ENNReal.measurable_ofReal.comp (measurable_productDensity (measurable_fixedQ choice hft))
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_ne_top)
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_ne_top)

end RieszChaos
