module

public import RieszChaos.ProofsB.InfoGram.PosteriorFixed

/-! # The fixed-data affinity is bounded by one -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

/-- The fixed affinity uses the same Hellinger integral as the posterior
measure formulation, hence is at most one for a fixed datum. -/
theorem infoGram_fixed_affinity_le_one {M : ℕ} {T t : ℝ}
    (x : FixedDatumRaw) (hx : IsFiniteFixedDatum M T x) (ht : t ∈ fixedTimeInterval T)
    (N : ℕ) (choice : FixedQChoice) :
    fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t ≤ 1 := by
  let D : ParameterizedLaw 0 := ⟨fun _ => fixedDatumProfile x 0,
    fun n s _ => fixedQ choice (fixedDatumProfile x) n s⟩
  rw [← infoGram_posterior_pointwise_fixed hx ht choice D 0 rfl rfl]
  haveI := hx.particleLaw_isProbability_profile N t
  haveI := hx.referenceLaw_isProbability choice N ht
  change (measureAffinity (posteriorF (le_refl N) (fixedDatumFlows x N) D t 0)
    (posteriorQ D N N t 0)).toReal ≤ 1
  unfold posteriorF posteriorQ
  rw [marginalLaw_self]
  change (measureAffinity
      (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t)
      (fixedReferenceLaw choice (fixedDatumProfile x) N t)).toReal ≤ 1
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top measureAffinity_le_one)
    ENNReal.one_ne_top).mpr measureAffinity_le_one

end RieszChaos
