module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux
public import RieszChaos.ProofsB.TwoLaw.S4S4GoodMeas

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos

lemma measurableSet_PredictionGoodRow_gen
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N) :
    MeasurableSet {Z : Config N | PredictionGoodRow C α T f χ row flow s N Z} := by
  have hEq : {Z : Config N | PredictionGoodRow C α T f χ row flow s N Z} =
      ⋂ j : Fin 2, ⋂ i : Fin N, ⋂ j₁ : Fin N, ⋂ j₂ : Fin N,
        {Z : Config N |
          PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z} := by
    ext Z
    simp [PredictionGoodRow]
  rw [hEq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
      measurableSet_predictionRowGoodAt_gen C hα hf hχ row hrow flow hs hN j i j₁ j₂

end RieszChaos.ProofsB.S10.M1
