module

public import RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux
public import RieszChaos.ProofsB.S3.GoodMeasure
public import RieszChaos.ProofsB.S3.MixGoodMain

/-!
# Measurability and finite-measure facts for the arbitrary-constant good-row event

Standalone boundary lemmas for the exact target statement of `mix_good_const`.
They verify that the bad-event set is measurable for every `c`, every `s`,
and every `N`, including the degenerate `N = 0` case, and record the
probability/finiteness facts needed to apply the Real coercion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

/-- `PredictionGoodRow` is measurable for every `N`, with `N = 0` handled
separately (the event is then `Set.univ`). -/
lemma measurableSet_predictionGoodRow_allN
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    MeasurableSet {Z : Config N |
      PredictionGoodRow C α T f χ row flow s N Z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hEq : {Z : Config 0 |
        PredictionGoodRow C α T f χ row flow s 0 Z} = Set.univ := by
      ext Z
      simp [PredictionGoodRow]
    rw [hEq]
    exact MeasurableSet.univ
  · exact RieszChaos.ProofsB.S10.M1.measurableSet_PredictionGoodRow
      C hα hf hχ row hrow flow hs hN

/-- Measurability of the bad event appearing in `mix_good_const`. -/
lemma measurableSet_predictionBadRow_allN
    (c : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    MeasurableSet {Z : Config N |
      ¬ PredictionGoodRow c α T f χ row flow s N Z} :=
  (measurableSet_predictionGoodRow_allN c hα hf hχ row hrow flow hs N).compl

/-- The product law is a finite measure (for every `N`, including `N = 0`). -/
lemma isFiniteMeasure_productLaw_allN (f : ℝ → Phase → ℝ) (s : ℝ) (N : ℕ)
    [IsFiniteMeasure (vlasovMeasure f s)] :
    IsFiniteMeasure (productLaw f s N) := by
  rw [productLaw_eq_pi]
  infer_instance

/-- The product law is a probability measure whenever the one-particle law is. -/
lemma isProbabilityMeasure_productLaw_allN (f : ℝ → Phase → ℝ) (s : ℝ) (N : ℕ)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    IsProbabilityMeasure (productLaw f s N) := by
  rw [productLaw_eq_pi]
  infer_instance

/-- The finite Real-coercion value of the bad event is at most `1` under the
product law (with probability-one one-particle law). -/
lemma measureReal_predictionBadRow_le_one
    (c : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    (productLaw f s N).real
      {Z : Config N | ¬ PredictionGoodRow c α T f χ row flow s N Z} ≤ 1 := by
  have : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw_allN f s N
  have hmeas := measurableSet_predictionBadRow_allN c hα hf hχ row hrow flow hs N
  have hle : (productLaw f s N)
      {Z : Config N | ¬ PredictionGoodRow c α T f χ row flow s N Z} ≤
        (productLaw f s N) Set.univ := measure_mono (Set.subset_univ _)
  have htop : (productLaw f s N) Set.univ ≠ ⊤ := measure_ne_top _ _
  have hreal := ENNReal.toReal_mono htop hle
  simpa [Measure.real, measure_univ] using hreal

/-- `Measure.real` is definitionally `ENNReal.toReal` of the measure value. -/
lemma measureReal_predictionBadRow_eq_toReal
    (c : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) :
    (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow c α T f χ row flow s N Z} =
      ((productLaw f s N)
        {Z : Config N | ¬ PredictionGoodRow c α T f χ row flow s N Z}).toReal :=
  rfl

end RieszChaos.ProofsB
