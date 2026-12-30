module

public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S4.S4GoodMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

theorem cut_repeat_good_meas {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Icc 0 T) (N : ℕ) :
    MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [PredictionGoodRow]
  · have heq : {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} =
        ⋂ (j : Fin 2), ⋂ (i : Fin N), ⋂ (j₁ : Fin N), ⋂ (j₂ : Fin N),
          {Z : Config N | PredictionRowGoodAt 1 α T f χ row flow s N j i j₁ j₂ Z} := by
      ext Z
      simp [PredictionGoodRow]
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
        measurableSet_predictionRowGoodAt 1 hα hf hχ row hrow flow hs hN j i j₁ j₂

end RieszChaos.ProofsB
