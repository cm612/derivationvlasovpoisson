module

public import RieszChaos.ProofsB.Dense.MarginalPosterior
public import RieszChaos.ProofsB.InfoGram.Average

/-! # From the active block posterior to the unconditional expectation -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal

/-- The genuine marginal version of active-block averaging; the weights and
reference still use the original particle count N, not the observed k. -/
theorem dense_average_independent_block {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T t a : ℝ} {N k ell M : ℕ} (hk : k ≤ N)
    (ha : 0 < a) (ht : t ∈ fixedTimeInterval T) (choice : FixedQChoice)
    (x : Ω → ParameterSpace ell → FixedDatumRaw)
    (D : Ω → ParameterizedLaw ell) (S : Ω → ℝ → Config N → Config N)
    (A : ℝ≥0∞)
    (hM : Measurable fun p : Ω × ParameterSpace ell =>
      denseActualMarginalAffinity choice N k (fixedDatumFlows (x p.1 p.2) N)
        (fixedDatumProfile (x p.1 p.2)) t)
    (hdata : ∀ᵐ ω ∂μ, ∀ᵐ η ∂uniformParameterMeasure a ell,
      IsFiniteFixedDatum M T (x ω η) ∧ fixedDatumFlows (x ω η) N = S ω ∧
      (D ω).f0 η = fixedDatumProfile (x ω η) 0 ∧
      (D ω).qt N t η = fixedQ choice (fixedDatumProfile (x ω η)) N t)
    (hpost : ∀ᵐ ω ∂μ, PosteriorDensityAssumptions (D ω) a N t ∧
      IsRieszParticleFlow 2 (S ω) ∧
      posteriorAveragedAffinity hk (S ω) (D ω) a t ≤ A) :
    (∫⁻ p : Ω × ParameterSpace ell,
      ENNReal.ofReal (denseActualMarginalAffinity choice N k (fixedDatumFlows (x p.1 p.2) N)
        (fixedDatumProfile (x p.1 p.2)) t) ∂μ.prod (uniformParameterMeasure a ell)) ≤ A := by
  letI : IsProbabilityMeasure (uniformParameterMeasure a ell) :=
    isProbabilityMeasure_uniformParameterMeasure ha
  have hm : Measurable (fun p : Ω × ParameterSpace ell =>
      ENNReal.ofReal (denseActualMarginalAffinity choice N k (fixedDatumFlows (x p.1 p.2) N)
        (fixedDatumProfile (x p.1 p.2)) t)) :=
    ENNReal.measurable_ofReal.comp hM
  rw [lintegral_prod _ hm.aemeasurable]
  rw [← show (∫⁻ _ω : Ω, A ∂μ) = A by simp]
  apply lintegral_mono_ae
  filter_upwards [hdata,hpost] with ω hω hp
  refine le_trans ?_ hp.2.2
  unfold posteriorAveragedAffinity
  apply lintegral_mono_ae
  filter_upwards [hω,ae_mem_parameterBox ha] with η hη hbox
  have hbox' : η ∈ doubledParameterBox a ell :=
    parameterBox_subset_doubledParameterBox ha.le hbox
  have hf := dense_posterior_pointwise_marginal hη.1 ht hk choice (D ω) η
    hη.2.2.1 hη.2.2.2 (hp.1.1 η hbox')
  rw [hη.2.1] at hf ⊢
  rw [← hf]
  exact ENNReal.ofReal_toReal_le

end RieszChaos
