module

public import RieszChaos.ProofsB.InfoGram.FixedDistribution
public import RieszChaos.ProofsB.InfoGram.AffinityBounds

/-! # The smooth distribution theorem from the posterior mean -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Filter
open scoped ENNReal

/-- The posterior supplies a nonnegative integral. Measurability and the
probability bound yield the ordinary expectation needed by the distribution
theorem. Neither integrability nor a second averaging estimate is assumed. -/
theorem infoGram_fixed_distribution_of_lintegral
    {T d C : ℝ} (L : FixedDataLaw T) (hT : 0 < T) (hd : 0 < d) (hC : 0 < C)
    (hm : letI : MeasurableSpace L.Ω := L.mΩ
      ∀ N choice t, Measurable fun ω => fixedAffinity N choice (L.flows ω N) (L.profile ω) t)
    (ha : ∀ᶠ N in atTop, ∀ choice, ∀ t ∈ fixedMidTimeInterval T,
      (∫⁻ ω, ENNReal.ofReal (fixedAffinity N choice (L.flows ω N) (L.profile ω) t) ∂L.μ) ≤
        ENNReal.ofReal (C*Real.exp (-(d*fixedLN N)))) :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedAveragedEventSupProbability L N choice (c*fixedLN N) ≤
          C*Real.exp (-(c*fixedLN N)) := by
  letI : MeasurableSpace L.Ω := L.mΩ
  letI : IsProbabilityMeasure L.μ := L.prob
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  apply infoGram_fixed_distribution_of_average
  refine ⟨T,L,2*d/3,C,n+2,hT,by positivity,hC,by omega,?_⟩
  intro N hN choice t ht
  let f := fun ω => fixedAffinity N choice (L.flows ω N) (L.profile ω) t
  have hnn : ∀ᵐ ω ∂L.μ, 0 ≤ f ω := ae_of_all _ fun _ => rnAffinityReal_nonneg _ _ _
  have hInt : Integrable f L.μ := (integrable_const (1:ℝ)).mono'
    (hm N choice t).aestronglyMeasurable (by
      filter_upwards [L.datum_ae,hnn] with ω hω h0
      rw [Real.norm_eq_abs,abs_of_nonneg h0]
      exact infoGram_fixed_affinity_le_one _ (hω.toFinite 6)
        (fixedMidTimeInterval_subset_timeInterval hT.le ht) N choice)
  refine ⟨hInt,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hInt.aestronglyMeasurable]
  have he : (3*(2*d/3)/2) = d := by ring
  rw [he]
  have hbound := hn N (by omega) choice t ht
  rw [neg_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (show 0 ≤ C*Real.exp (-(d*fixedLN N)) by positivity))

end RieszChaos
