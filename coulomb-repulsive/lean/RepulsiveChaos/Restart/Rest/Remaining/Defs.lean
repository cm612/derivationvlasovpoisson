module
public import RepulsiveChaos.Step.Comparison.Defs

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Excluded pairs of IP3: both labels in the retained list, or `i` large with `j` in its component. -/
def excludedPair {N : ℕ} (tuning : StepTuning) (s : PhysicalStep N) (S : Finset (Fin N)) (i j : Fin N) : Prop :=
  (i ∈ S ∧ j ∈ S) ∨ (i ∈ largeLabels tuning (physical s) s.a s.b ∧ j ∈ componentLabels (physical s) s.a s.b (stepSide tuning N) i)

/-- The time slice (without the charge) of the remaining pairs, the integrand of `step_remaining_pairs`. -/
noncomputable def remSlice {N : ℕ} (χ : ℝ → ℝ) (tuning : StepTuning) (s : PhysicalStep N) (S : Finset (Fin N)) (u : ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (if excludedPair tuning s S i j then 0 else centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j))

end RepulsiveChaos.RestartRest
