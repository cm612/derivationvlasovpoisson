module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.MicJExpect

/-! Version for two laws of
`RieszChaos.ProofsB.S9.MicJExpect`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

noncomputable def predictionJExpectation_gen (lawD : ℝ → Phase → ℝ) (f : ℝ → Phase → ℝ) (C : ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) : ℝ :=
  ∫ z' : Phase, predictionJAt C row N lval Φ s z z' ∂(vlasovMeasure lawD s)

end RieszChaos
