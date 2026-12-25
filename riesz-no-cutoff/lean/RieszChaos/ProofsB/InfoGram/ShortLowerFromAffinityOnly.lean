module

public import RieszChaos.ProofsB.InfoGram.ShortCorollaryReduction
public import RieszChaos.ProofsB.InfoGram.AffinityGrid

/-! # The finite-data lower argument needs only measurable affinities -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

theorem fixed_short_lower_from_affinity_only {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ) (t : ℕ→ℝ) {T d : ℝ} {χ : ℝ→ℝ}
    (hT : 0<T) (hd : 0<d) (s : ℕ→ℕ) (hs : StrictMono s)
    (ht : ∀ j,t (s j)∈fixedTimeInterval T) (hN : ∀ j,2 ≤ s j)
    (x : Ω→FixedDatumRaw) (hx : ∀ᵐ p ∂μ,IsFiniteFixedDatum M T (x p))
    (hm : ∀ j,Measurable (fun p=>fixedAffinity (s j) .pure
      (fixedDatumFlows (x p) (s j)) (fixedDatumProfile (x p)) (t (s j))))
    (hAvg : ∀ᶠ j in atTop,
      (∫ p,fixedAffinity (s j) .pure (fixedDatumFlows (x p) (s j))
        (fixedDatumProfile (x p)) (t (s j)) ∂μ)≤1-d) :
    ¬ ShortTVLimitZero M t := by
  intro hZero
  let F (j : ℕ) (p : Ω) := fixedAffinity (s j) .pure
    (fixedDatumFlows (x p) (s j)) (fixedDatumProfile (x p)) (t (s j))
  have hBd (j : ℕ) : ∀ᵐ p ∂μ,‖F j p‖≤1 := hx.mono fun p hp=>by
    rw [Real.norm_of_nonneg (fixedAffinity_nonneg _ _ _ _ _)]
    exact infoGram_fixed_affinity_le_one _ hp (ht j) (s j) .pure
  have hLim : ∀ᵐ p ∂μ,Tendsto (fun j=>F j p) atTop (𝓝 1) := hx.mono fun p hp=>by
    have hTV := (hZero T hT (x p) hp .pure).comp hs.tendsto_atTop
    have hv := finiteFixedDatum_to_variant hp χ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun j=>1-fixedTVLaw (s j) .pure (x p) (t (s j))) (h:=fun _=>1)
      ?_ tendsto_const_nhds (Eventually.of_forall fun j=>?_) (Eventually.of_forall fun j=>?_)
    · simpa only [Function.comp_def,sub_zero] using tendsto_const_nhds.sub hTV
    · have h := variant_one_sub_affinity_le_tv hv (hN j) (ht j) .pure
      change 1-F j p ≤ variantDatumTV (variantDatumOfFixed (x p)) (s j) .pure (t (s j)) at h
      have he : variantDatumTV (variantDatumOfFixed (x p)) (s j) .pure (t (s j))=
          fixedTVLaw (s j) .pure (x p) (t (s j)) := by
        unfold fixedTVLaw fixedTVLawOf variantDatumTV variantDatumParticleLaw variantDatumReferenceLaw
        simp only [variantDatumInitial_ofFixed,variantDatumProfile_ofFixed,variantDatumFlows_ofFixed,hp.initial_eq]
      rw [he] at h
      linarith
    · exact infoGram_fixed_affinity_le_one _ hp (ht j) (s j) .pure
  have hI := tendsto_integral_of_dominated_convergence (fun _ : Ω=> (1:ℝ))
    (fun j=>(hm j).aestronglyMeasurable) (integrable_const _) hBd hLim
  have hI' : Tendsto (fun j=>∫ p,F j p ∂μ) atTop (𝓝 1) := by
    simpa [Measure.real, F] using hI
  have H := le_of_tendsto hI' hAvg
  linarith

end RieszChaos.ProofsB
