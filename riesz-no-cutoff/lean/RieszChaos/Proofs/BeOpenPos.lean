module

public import RieszChaos.Setting.Linearised

/-!
# Open-positivity of the initial Vlasov measure

For a profile with positive, measurable initial density `f 0`, the measure
`vlasovMeasure f 0 = volume.withDensity (ofReal ∘ f 0)` is open-positive.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RieszChaos.Proofs

/-- A positive measurable density gives an open-positive measure. -/
theorem be_openPos_of_pos {f : ℝ → Phase → ℝ} (hmeas : Measurable (f 0))
    (hpos : ∀ z : Phase, 0 < f 0 z) : (vlasovMeasure f 0).IsOpenPosMeasure := by
  have h : (volume : Measure Phase) ≪ vlasovMeasure f 0 := by
    unfold vlasovMeasure
    refine withDensity_absolutelyContinuous' ?_ ?_
    · exact (hmeas.ennreal_ofReal).aemeasurable
    · exact Filter.Eventually.of_forall fun z => by
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact hpos z
  exact h.isOpenPosMeasure

end RieszChaos.Proofs
