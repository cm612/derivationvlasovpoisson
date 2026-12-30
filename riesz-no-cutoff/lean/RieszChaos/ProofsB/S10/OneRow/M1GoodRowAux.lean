module

public import RieszChaos.ProofsB.S3.GoodRowMain
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.S10.AllR.S10AllRCoreCore

/-!
# One-row good-event helpers for S10

`PredictionGoodRow` is the row-restricted good event of `S3/GoodRowDefs`.
Here we extract from it the two facts used by the S10 row estimates:

* `measurableSet_PredictionGoodRow`: measurability of the row event,
  obtained from `measurableSet_predictionRowGoodAt`;
* `predictionRowSum_J_le_good_row`: on `PredictionGoodRow`, the row sum of
  `J^l` is bounded by `K * (Cg * predictionTarget)` for the fixed row,
  without passing through the both-row event `PredictionGood`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos

/-- `PredictionGoodRow` is measurable as a finite intersection of the
measurable row events. -/
lemma measurableSet_PredictionGoodRow
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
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
      measurableSet_predictionRowGoodAt C hα hf hχ row hrow flow hs hN j i j₁ j₂

/-- Row-sum bound from the fixed-row forbidden region removed.  This is the
one-row form of `predictionRowSum_J_le_good`: the hypothesis is
`PredictionGoodRow` for the same row `row`, with no `r : Fin 2` index. -/
lemma predictionRowSum_J_le_good_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    {Cg K : ℝ} (hK : 0 ≤ K)
    (hgood : PredictionGoodRow Cg α T f χ row flow s N Z)
    (_hrow : IsSignScaleRow row) (_hN : 1 ≤ N) (jR : Fin 2)
    (hKH : ∀ k p : Fin N,
      predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z ≤
        K * predictionH row N (predictionRadii row N jR) flow.Φ s k p Z)
    (i0 j0 : Fin N) :
    ∀ k ∈ predictionIndexSet i0 j0,
      predictionRowSum (predictionJMatrix row N (predictionRadii row N jR) flow.Φ s Z)
        (predictionIndexSet i0 j0) k ≤
        K * (Cg * predictionTarget row N jR) := by
  intro k hk
  have hdiag : predictionJ row N (predictionRadii row N jR) flow.Φ s k k Z = 0 :=
    predictionJ_self_eq_zero row N (predictionRadii row N jR) flow.Φ s k Z
  have hsum_eq : predictionRowSum
      (predictionJMatrix row N (predictionRadii row N jR) flow.Φ s Z)
      (predictionIndexSet i0 j0) k =
      ∑ p ∈ (predictionIndexSet i0 j0).erase k,
        predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z := by
    unfold predictionRowSum predictionJMatrix
    exact (Finset.sum_erase (s := predictionIndexSet i0 j0)
      (f := fun p => predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z)
      hdiag).symm
  rw [hsum_eq]
  have hset : (predictionIndexSet i0 j0).erase k = predictionOmitIndex k i0 j0 := by
    ext l
    simp only [Finset.mem_erase, mem_predictionIndexSet, mem_predictionOmitIndex]
  have hstep : ∑ p ∈ (predictionIndexSet i0 j0).erase k,
        predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z ≤
      K * predictionHSum row N (predictionRadii row N jR) flow.Φ s k i0 j0 Z := by
    rw [hset]
    unfold predictionHSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    exact hKH k p
  refine le_trans hstep ?_
  -- extract the `HSum` bound from `PredictionGoodRow` at `u = 0`
  have hgoodAt := hgood jR k i0 j0
  unfold PredictionRowGoodAt at hgoodAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH row N) := by
    refine ⟨le_rfl, ?_⟩
    unfold signH lengthScale
    positivity
  have h0 := hgoodAt 0 h0mem
  have hproc : predictionForceProcess α T χ f row flow s N
      (predictionRadii row N jR) k i0 j0 0 Z = 0 := by
    simp [predictionForceProcess]
  rw [hproc] at h0
  have hH : predictionHSum row N (predictionRadii row N jR) flow.Φ s k i0 j0 Z ≤
      Cg * predictionTarget row N jR := by
    simpa using h0
  exact mul_le_mul_of_nonneg_left hH hK

end RieszChaos.ProofsB.S10.M1
