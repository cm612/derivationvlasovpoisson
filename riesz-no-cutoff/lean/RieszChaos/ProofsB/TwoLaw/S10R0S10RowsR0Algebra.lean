module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Algebra

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R0.S10RowsR0Algebra`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma vlasovMeasure_ae_ne_gen {lawD : ℝ → Phase → ℝ} (s : ℝ) (z : Phase) :
    ∀ᵐ w ∂(vlasovMeasure lawD s), w ≠ z := by
  have hvol : NullSingletonClass (volume : Measure Phase) :=
    Measure.IsAddHaarMeasure.nullSingletonClass (volume : Measure Phase)
  have : NullSingletonClass (volume : Measure Phase) := hvol
  have : NullSingletonClass (vlasovMeasure lawD s) :=
    MeasureTheory.nullSingletonClass_withDensity (fun z : Phase => ENNReal.ofReal (lawD s z))
  exact MeasureTheory.Measure.ae_ne (vlasovMeasure lawD s) z

end RieszChaos.ProofsB.S10
