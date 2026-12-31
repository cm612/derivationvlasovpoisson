module

public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S4.S4Row


set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos


lemma m7rf_prediction_good_row_bound_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {C : ℝ} (hC : 0 ≤ C)
    (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (Z : Config N)
    (hgood : PredictionGoodRow C α T f χ row flow s N Z)
    (j : Fin 2) (i j₁ j₂ : Fin N) :
    predictionHSum row N (predictionRadii row N j) flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget row N j := by
  have hgoodAt := hgood j i j₁ j₂
  unfold PredictionRowGoodAt at hgoodAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH row N) := by
    refine ⟨le_rfl, ?_⟩
    unfold signH lengthScale
    positivity
  have h0 := hgoodAt 0 h0mem
  have hproc : predictionForceProcess α T χ f row flow s N
      (predictionRadii row N j) i j₁ j₂ 0 Z = 0 := by
    simp [predictionForceProcess]
  rw [hproc] at h0
  simpa using h0

end RieszChaos

namespace RieszChaos.ProofsB.S7

open RieszChaos
open RieszChaos.ProofsB.S11


lemma m7rf_measurableSet_fiberGoodRow_of_profile
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {n : ℕ} {N : ℕ}
    {i j : Fin N} (Z : Config N) :
    MeasurableSet {z : Phase |
      fiberGoodRow α T f χ row flow n s N i j Z z} := by
  unfold fiberGoodRow
  exact (oneRow_good_measurableSet 1 hα hf hχ row hrow flow hs N).preimage
    (measurable_update Z)

end RieszChaos.ProofsB.S7
