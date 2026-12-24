module

public import RepulsiveChaos.Final.Example.Solution
public import RepulsiveChaos.Final.Example.Nonstationary

/-!
# Assembly of the example (FE8)

The regularity statement FE6 (`example_data_class`) is taken as the hypothesis `hreg`, with its exact
statement; FE5 gives the solution and FE7 the non-stationarity.
-/

@[expose] public section

namespace RepulsiveChaos.FinalProofs

open MeasureTheory Set Filter

/-- (FE8) Assembly of `repulsive_example`, given the regularity statement FE6 as hypothesis. -/
theorem repulsive_example_assembly
    (hreg : ∀ {f : ℝ → Phase → ℝ}, CoulombCutoff.IsClassicalVPSolution 1 f → f 0 = exampleDensity →
      ∃ T pad C c : ℝ, RepulsiveData T pad C c f) :
    ∃ T pad C c : ℝ, ∃ f : ℝ → Phase → ℝ,
      RepulsiveData T pad C c f ∧ f 0 = exampleDensity ∧
      (∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z) := by
  obtain ⟨f, hf, h0⟩ := example_solution_exists
  obtain ⟨T, pad, C, c, hR⟩ := hreg hf h0
  exact ⟨T, pad, C, c, f, hR, h0, example_nonstationary hR h0⟩

end RepulsiveChaos.FinalProofs
