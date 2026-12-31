module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.Helpers
public import RieszChaos.ProofsB.TwoLaw.S11OneRowOneRowGood

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.Helpers`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

end RieszChaos

namespace RieszChaos.ProofsB.S7

open RieszChaos
open RieszChaos.ProofsB.S11

lemma m7rf_measurableSet_fiberGoodRow_of_profile_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : GPath α T f) (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {n : ℕ} {N : ℕ}
    {i j : Fin N} (Z : Config N) :
    MeasurableSet {z : Phase |
      fiberGoodRow α T f χ row flow n s N i j Z z} := by
  unfold fiberGoodRow
  exact (oneRow_good_measurableSet_gen 1 hα hf hχ row hrow flow hs N).preimage
    (measurable_update Z)

end RieszChaos.ProofsB.S7
