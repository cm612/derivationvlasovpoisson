module
public import ThermalChaos.Final.ClaimDefs
public import ThermalChaos.Final.Assembly
public import ThermalChaos.Final.Moving
public import ThermalChaos.Final.Sharp

/-! The claims of the paper, all together. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set

theorem thermal_claims :
    GreenClaim ∧ ExamplesClaim ∧ AttractionClaim ∧ PartitionClaim ∧ RepulsionClaim ∧ PathsClaim ∧ EncountersClaim ∧
      EmpiricalClaim ∧ MotionClaim ∧ FixedMarksClaim ∧ LongTimeClaim ∧ SharpClaim :=
  ⟨torusGreen_exists_unique, ⟨torus_equilibrium, trap_equilibrium_example⟩, attraction_of_lemmas,
    fun g hg Cρ hCρ => by
      obtain ⟨C, hC, h⟩ := partition_estimate g hg Cρ hCρ
      exact ⟨C, hC, fun ρ hρ N hN s hs => ⟨(h ρ hρ N hN s hs).1, Real.log_nonneg (h ρ hρ N hN s hs).2.1,
        (h ρ hρ N hN s hs).2.2⟩⟩,
    repulsive_entropy_of_lemmas, paths_of_lemmas, no_close_encounters, empirical_paths, moving_claim,
    fixed_marks_partition, long_time_attraction, sharp_claim⟩

end ThermalChaos
