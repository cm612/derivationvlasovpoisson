module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1S9Adapter
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Algebra

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1S9Adapter`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma integral_predictionJKernelOffDiag_eq_gen {lawD : ℝ → Phase → ℝ} (s : ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (z : Phase) :
    (∫ z' : Phase, predictionJKernelOffDiag row N lval Φ s z z'
        ∂(vlasovMeasure lawD s)) =
      ∫ z' : Phase, predictionJKernel row N lval Φ s z z'
        ∂(vlasovMeasure lawD s) := by
  refine integral_congr_ae ?_
  filter_upwards [RieszChaos.ProofsB.S10.vlasovMeasure_ae_ne_gen s z] with z' hz'
  unfold predictionJKernelOffDiag
  rw [ite_eq_right hz']

lemma integral_predictionJKernelOffDiag_mul_eq_gen {lawD : ℝ → Phase → ℝ} (s : ℝ)
    (α : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (z : Phase) (ζ : Pos) :
    (∫ z' : Phase, predictionJKernelOffDiag row N lval Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s)) =
      ∫ z' : Phase, predictionJKernel row N lval Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s) := by
  refine integral_congr_ae ?_
  filter_upwards [RieszChaos.ProofsB.S10.vlasovMeasure_ae_ne_gen s z] with z' hz'
  unfold predictionJKernelOffDiag
  rw [ite_eq_right hz']

end RieszChaos.ProofsB.S10.R1
