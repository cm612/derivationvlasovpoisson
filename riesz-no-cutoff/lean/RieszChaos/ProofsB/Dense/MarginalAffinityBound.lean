module

public import RieszChaos.ProofsB.Dense.MarginalPosterior

/-! # Actual observed marginal affinities are probabilities' overlaps -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

theorem dense_marginal_affinity_le_one {M N k : ℕ} {T t : ℝ}
    (x : FixedDatumRaw) (hx : IsFiniteFixedDatum M T x) (ht : t∈fixedTimeInterval T)
    (hk : k≤N) (choice : FixedQChoice) :
    denseActualMarginalAffinity choice N k (fixedDatumFlows x N) (fixedDatumProfile x) t ≤ 1 := by
  let D : ParameterizedLaw 0 := ⟨fun _ => fixedDatumProfile x 0,
    fun n s _ => fixedQ choice (fixedDatumProfile x) n s⟩
  have hD : IsPositiveProbabilityDensity (D.f0 0) := by
    change IsPositiveProbabilityDensity (fixedDatumProfile x 0)
    refine ⟨hx.positive 0 ⟨le_rfl,hx.hT.le⟩,?_ ,?_⟩
    · rw [hx.initial_eq]; exact hx.initial_integrable
    · rw [hx.initial_eq]; exact hx.initial_mass_one
  rw [← dense_posterior_pointwise_marginal hx ht hk choice D 0 rfl rfl hD]
  haveI := hx.particleLaw_isProbability_profile N t
  haveI := isProbabilityMeasure_marginalLaw hk (fixedDatumFlows x N) (fixedDatumProfile x 0) t
  haveI := hx.referenceMarginalLaw_isProbability choice N k ht
  change (measureAffinity
    (marginalLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t k hk)
    (fixedReferenceMarginalLaw choice (fixedDatumProfile x) N k t)).toReal ≤ 1
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top measureAffinity_le_one)
    ENNReal.one_ne_top).mpr measureAffinity_le_one

end RieszChaos
