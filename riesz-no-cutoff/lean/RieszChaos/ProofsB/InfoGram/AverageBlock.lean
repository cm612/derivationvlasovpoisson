module

public import RieszChaos.ProofsB.InfoGram.PosteriorFixed
public import RieszChaos.ProofsB.InfoGram.Average

/-! # From the active block posterior to the unconditional expectation -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal

/-- Conditional posterior control on the active block of independent
parameters implies the same bound after integrating the other blocks.
Agreements with both posterior laws are needed only almost everywhere. -/
theorem infoGram_average_independent_block {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T t a : ℝ} {N ell M : ℕ}
    (ha : 0 < a) (ht : t ∈ fixedTimeInterval T) (choice : FixedQChoice)
    (x : Ω → ParameterSpace ell → FixedDatumRaw)
    (D : Ω → ParameterizedLaw ell) (S : Ω → ℝ → Config N → Config N)
    (A : ℝ≥0∞)
    (hM : Measurable fun p : Ω × ParameterSpace ell =>
      fixedAffinity N choice (fixedDatumFlows (x p.1 p.2) N)
        (fixedDatumProfile (x p.1 p.2)) t)
    (hdata : ∀ᵐ ω ∂μ, ∀ᵐ η ∂uniformParameterMeasure a ell,
      IsFiniteFixedDatum M T (x ω η) ∧ fixedDatumFlows (x ω η) N = S ω ∧
      (D ω).f0 η = fixedDatumProfile (x ω η) 0 ∧
      (D ω).qt N t η = fixedQ choice (fixedDatumProfile (x ω η)) N t)
    (hpost : ∀ᵐ ω ∂μ, PosteriorDensityAssumptions (D ω) a N t ∧
      IsRieszParticleFlow 2 (S ω) ∧
      posteriorAveragedAffinity (le_refl N) (S ω) (D ω) a t ≤ A) :
    (∫⁻ p : Ω × ParameterSpace ell,
      ENNReal.ofReal (fixedAffinity N choice (fixedDatumFlows (x p.1 p.2) N)
        (fixedDatumProfile (x p.1 p.2)) t) ∂μ.prod (uniformParameterMeasure a ell)) ≤ A := by
  letI : IsProbabilityMeasure (uniformParameterMeasure a ell) :=
    isProbabilityMeasure_uniformParameterMeasure ha
  have hm : Measurable (fun p : Ω × ParameterSpace ell =>
      ENNReal.ofReal (fixedAffinity N choice (fixedDatumFlows (x p.1 p.2) N)
        (fixedDatumProfile (x p.1 p.2)) t)) :=
    ENNReal.measurable_ofReal.comp hM
  rw [lintegral_prod _ hm.aemeasurable]
  rw [← show (∫⁻ _ω : Ω, A ∂μ) = A by simp]
  apply lintegral_mono_ae
  filter_upwards [hdata,hpost] with ω hω hp
  refine le_trans ?_ hp.2.2
  unfold posteriorAveragedAffinity
  apply lintegral_mono_ae
  filter_upwards [hω] with η hη
  have hf := infoGram_posterior_pointwise_fixed hη.1 ht choice (D ω) η hη.2.2.1 hη.2.2.2
  rw [hη.2.1] at hf ⊢
  rw [← hf]
  exact ENNReal.ofReal_toReal_le

end RieszChaos
