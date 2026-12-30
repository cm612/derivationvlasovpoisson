module

public import RieszChaos.ProofsB.InfoGram.PosteriorFixed
public import RieszChaos.ProofsB.Dense.ActualMarginalAffinity

/-! # Positive-part posterior bounds are bounds for the actual marginal affinity -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

theorem dense_posterior_pointwise_marginal {M N k ell : ℕ} {T t : ℝ}
    {x : FixedDatumRaw} (hx : IsFiniteFixedDatum M T x) (ht : t ∈ fixedTimeInterval T)
    (hk : k ≤ N) (choice : FixedQChoice) (D : ParameterizedLaw ell) (η : ParameterSpace ell)
    (h₀ : D.f0 η = fixedDatumProfile x 0)
    (hq : D.qt N t η = fixedQ choice (fixedDatumProfile x) N t)
    (hD : IsPositiveProbabilityDensity (D.f0 η)) :
    (posteriorPointwiseAffinity hk (fixedDatumFlows x N) D t η).toReal =
      denseActualMarginalAffinity choice N k (fixedDatumFlows x N) (fixedDatumProfile x) t := by
  let S := fixedDatumFlows x N
  let f := fixedDatumProfile x
  have hf : Measurable (D.f0 η) := by
    rw [h₀, hx.initial_eq]
    exact hx.contDiff_initial.continuous.measurable
  have hqt : Measurable (D.qt N t η) := by
    rw [hq]
    exact measurable_fixedQ choice (hx.contDiff_time t ht).continuous.measurable
  have hFe := posteriorF_eq_withDensity (hk := hk) (t := t) (hx.flows N)
    (fun z => (hD.positive z).le) hf
  have hQe := posteriorQ_eq_withDensity (D := D) (N := N) (k := k) (t := t) (η := η) hqt
  have hFmeas := measurable_posteriorFDensity_fixed hk
    (measurable_posteriorFullDensity_fixed (t := t) (hx.flows N) hf)
  have hQmeas := measurable_posteriorQDensity_fixed (k := k) hqt
  have hFtop := posteriorFDensity_ae_ne_top (hk := hk) (t := t) (hx.flows N) hD hf
  have hQtop : ∀ᵐ Z : Config k ∂(volume : Measure (Config k)),
      posteriorQDensity D N k t η Z ≠ ⊤ :=
    ae_of_all _ (fun Z => posteriorQDensity_ne_top Z)
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  have he : posteriorPointwiseAffinity hk S D t η =
      rnAffinity (volume : Measure (Config k)) (posteriorF hk S D t η) (posteriorQ D N k t η) := by
    unfold posteriorPointwiseAffinity
    rw [hFe,hQe]
    exact infoGram_affinity_withDensity volume hFmeas hQmeas hFtop hQtop
  change (posteriorPointwiseAffinity hk S D t η).toReal =
    denseActualMarginalAffinity choice N k S f t
  rw [he,denseActualMarginalAffinity,dite_eq_left hk]
  unfold posteriorF posteriorQ fixedReferenceMarginalLaw fixedReferenceMeasure rnAffinityReal
  rw [h₀,hq]

end RieszChaos
