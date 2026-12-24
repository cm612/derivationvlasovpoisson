module

public import RepulsiveChaos.Final.Example.Datum

/-!
# A global solution with the example datum (FE5)

Wrapper of Part A's `CoulombCutoff.exists_vpSolution_of_isShortDatum` with `ω = 1`, the repulsive
sign of `E f t = selfField 1 f t` (`RepulsiveChaos.E`).
-/

@[expose] public section

namespace RepulsiveChaos.FinalProofs

open MeasureTheory

/-- (FE5) A global classical solution with this datum exists. -/
theorem example_solution_exists : ∃ f : ℝ → Phase → ℝ, CoulombCutoff.IsClassicalVPSolution 1 f ∧ f 0 = exampleDensity := by
  obtain ⟨M, hM⟩ := example_isShortDatum
  exact CoulombCutoff.exists_vpSolution_of_isShortDatum (Or.inl rfl) _ _ _ _ hM

end RepulsiveChaos.FinalProofs
