module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.AllR.S10AllRCore
public import RieszChaos.ProofsB.TwoLaw.S9MicJDefs

/-! Version for two laws of
`RieszChaos.ProofsB.S10.AllR.S10AllRCore`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma predictionJ_le_predictionH_65_gen {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (k p : Fin N) :
    predictionJ row N lval flow.Φ s k p Z ≤
      65 * predictionH row N lval flow.Φ s k p Z := by
  rw [predictionJ_eq_s9]
  simpa using predictionJ_le_predictionH_gen flow hframe hrow hN
    (C := 1) (by norm_num) hlval s hs k p Z

end RieszChaos.ProofsB.S10
