module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Pinsker's inequality

Realises Pinsker's inequality used to pass from relative entropy to total variation (rev4 §2,
deduction of `eq:tv` from the entropy bound; R4.2.x, E9; node A.I6.8).
Normalisation: Mathlib's `tvDist μ ν = |μ - ν|(univ)` is the `L¹` distance (twice the paper's
`sup_A |μ(A) - ν(A)|`), for which Pinsker reads `tvDist ≤ √(2 KL)`; this is the constant stated
(PLAN S8, D2: the factor `2` relative to the paper is absorbed in `C`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory

/-- Pinsker (A.I6.8), for Mathlib's `tvDist` (`L¹` normalisation) and finite `klDiv`:
`tvDist μ ν ≤ √(2 · KL(μ ‖ ν))` for probability measures. -/
theorem tvDist_le_sqrt_klDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : klDiv μ ν ≠ ⊤) :
    tvDist μ ν ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  sorry

end CoulombCutoff
