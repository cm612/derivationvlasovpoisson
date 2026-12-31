module

public import RieszChaos.ProofsB.S3.MixAdapters.MixLawProps

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Centring adapter for the conditional mean of one integrated force
summand: the mean under the mixture law differs from the mean under `g` by
at most `2 η_N (1/N) C_Q l^{-1+d}`. -/
lemma predictionForcePairMean_mixture_sub_norm_le {α T : ℝ}
    {g : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T g}
    {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g flow.Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) flow.Φ)
    (hGcont : Continuous G) (hGint : Integrable G)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G flow.Φ t z)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (N : ℕ) (hN : 1 ≤ N) {lval s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q : ℝ} (hcap : ∀ z z' : Phase,
      ∫ r in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (independentRel flow.Φ s r z z'))
            (velocity (independentRel flow.Φ s r z z'))‖ ≤
        C_Q * lval ^ (-1 + (row.d : ℝ)))
    (z : Phase) :
    ‖predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure (F N) s) z -
        predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure g s) z‖ ≤
      2 * mixWeight N * ((1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ)))) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob_g : IsProbabilityMeasure (vlasovMeasure g s) :=
    flat_vlasovMeasure_prob hflat hframe hsprof
  haveI hprob_h : IsProbabilityMeasure (vlasovMeasure (mixComp G flow.Φ) s) :=
    component_vlasovMeasure_prob hα hflat hclamped hGcont hGint hGpos hGmass s
  let φ : Phase → Pos := fun z' =>
    predictionForcePair α χ row N lval flow.Φ s u z z'
  have hφmeas : Measurable φ := by
    have h := measurable_predictionForcePair (α := α) hχ row N lval flow s u
    simpa [φ, Function.comp_def] using
      h.comp (measurable_const.prodMk (measurable_id : Measurable fun z' : Phase => z'))
  have hbound : ∀ z' : Phase, ‖φ z'‖ ≤
      (1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ))) := by
    intro z'
    exact predictionForcePair_norm_le hχ row hN lval flow hflat.hT hs hu hrow z z'
      (hcap z z')
  have hB0 : 0 ≤ (1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ))) := by
    have := hbound 0
    exact le_trans (norm_nonneg _) this
  have hintg : Integrable φ (vlasovMeasure g s) :=
    Integrable.of_bound hφmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  have hinth : Integrable φ (vlasovMeasure (mixComp G flow.Φ) s) :=
    Integrable.of_bound hφmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  have hres := integral_mixture_sub_norm_le hflat hframe.characteristics hGcont
    hnonneg hGpos hF N hsprof hprob_g hprob_h φ hintg hinth hbound
  simpa [φ, predictionForcePairMean] using hres

end RieszChaos.ProofsB.MixAdapters
