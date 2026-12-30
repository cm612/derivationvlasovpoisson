module

public import RieszChaos.Information.ShortDenseDefs
public import RieszChaos.ProofsB.InfoGram.PosteriorFixed

/-! # Affinity-to-variation transfer on the actual fixed-data laws -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

/-- The fixed-datum hypotheses supply all density and measurability inputs
of the variation comparison, with no separate assumption on the joint law. -/
theorem infoGram_one_sub_affinity_le_tv {M : ℕ} {T t : ℝ}
    (x : FixedDatumRaw) (hx : IsFiniteFixedDatum M T x)
    (choice : FixedQChoice) (N : ℕ) (ht : t ∈ fixedTimeInterval T) :
    1-fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t ≤ fixedTVLaw N choice x t := by
  let f := fixedDatumProfile x
  let S := fixedDatumFlows x N
  have hf : Measurable (f 0) := by
    change Measurable (fixedDatumProfile x 0)
    rw [hx.initial_eq]
    exact hx.contDiff_initial.continuous.measurable
  have hn : ∀ z, 0 ≤ f 0 z := by
    intro z
    change 0 ≤ fixedDatumProfile x 0 z
    rw [hx.initial_eq]
    exact hx.initial_nonneg z
  have hF := posterior_particleLaw_eq_withDensity_jointDensity_of_flow (hx.flows N) hf hn t
  let j := jointDensity (collisionFreeFlowModification S) (f 0) t
  let q : Config N → ℝ := productDensity (fixedQ choice f N t)
  have hj : Measurable j := by
    unfold j jointDensity
    exact Finset.measurable_prod _ fun i _ => hf.comp ((measurable_pi_apply i).comp
      ((collisionFreeFlowModification_isRieszParticleFlow (hx.flows N)).measurable (-t)))
  have hj₀ (z) : 0 ≤ j z := by
    unfold j jointDensity
    exact Finset.prod_nonneg fun i _ => hn _
  have hft : Measurable (f t) := (hx.contDiff_time t ht).continuous.measurable
  have hft₀ (z) : 0 ≤ f t z := (hx.positive t ht z).le
  have hQ := fixedReferenceLaw_eq_withDensity_productDensity choice f N t hft hft₀
  have hq : Measurable q := measurable_productDensity (measurable_fixedQ choice hft)
  have hq₀ (z) : 0 ≤ q z := by
    unfold q productDensity
    exact Finset.prod_nonneg fun i _ => fixedQ_nonneg choice hft₀ _
  haveI : SigmaFinite (volume : Measure (Config N)) := sigmaFinite_volume_config N
  have H := one_sub_rnAffinityReal_le_tvDistPaper_withDensity
    (lam := (volume : Measure (Config N))) hj hq hj₀ hq₀
    (by rw [← hF]; exact hx.particleLaw_isProbability_profile N t)
    (by rw [← hQ]; exact hx.referenceLaw_isProbability choice N ht)
  change 1-rnAffinityReal volume (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)
    ≤ tvDistPaper (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)
  rw [hF,hQ]
  exact H

end RieszChaos
