module

public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S3.GoodRowUniform
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux

/-!
# One-row good-event indicator and the two `transcost` parts

`S11Inputs.goodInd` is the indicator of the legacy two-row event
`PredictionGood 1` (both sign rows simultaneously).  For the row-wise LT
migration ordered at 19:37 we use the one-row event
`PredictionGoodRow 1 α T f χ row flow s N` at the fixed row `row` of the
scale row.

This module introduces:

* `goodIndRow`: the indicator of `PredictionGoodRow 1 ... row`;
* `transcostGoodPartRow` and `transcostBadPartRow`: the two parts of
  `transcostLHS` split along `goodIndRow` (exact analogues of
  `transcostGoodPart` and `transcostBadPart`);
* the elementary `[0,1]`, measurability and integrability facts;
* `goodInd_le_goodIndRow`: the legacy two-row good set is contained in the
  one-row good set at any sign row.

The legacy declarations are not touched or redefined.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Indicator of the one-row good event `PredictionGoodRow 1` at the fixed
sign row `row`. -/
noncomputable def goodIndRow (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ)
    (Z : Config N) : ℝ := by
  classical
  exact if PredictionGoodRow 1 α T f χ row flow s N Z then 1 else 0

/-- Contribution of the one-row good event to `eq:transcost`. -/
noncomputable def transcostGoodPartRow (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)

/-- Contribution of the complement of the one-row good event to
`eq:transcost`. -/
noncomputable def transcostBadPartRow (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)

lemma goodIndRow_mem_Icc {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (Z : Config N) :
    0 ≤ goodIndRow α T f χ row flow s N Z ∧
      goodIndRow α T f χ row flow s N Z ≤ 1 := by
  unfold goodIndRow
  split_ifs <;> norm_num

lemma goodIndRow_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (Z : Config N) :
    0 ≤ goodIndRow α T f χ row flow s N Z :=
  (goodIndRow_mem_Icc Z).1

lemma goodIndRow_eq_one_of_mem {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {Z : Config N} (h : PredictionGoodRow 1 α T f χ row flow s N Z) :
    goodIndRow α T f χ row flow s N Z = 1 := by
  simp [goodIndRow, h]

lemma goodIndRow_eq_zero_of_not_mem {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {Z : Config N} (h : ¬ PredictionGoodRow 1 α T f χ row flow s N Z) :
    goodIndRow α T f χ row flow s N Z = 0 := by
  simp [goodIndRow, h]

/-- Measurability of the one-row good event, including the degenerate case
`N = 0` (where the event is vacuous). -/
lemma oneRow_good_measurableSet (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) :
    MeasurableSet {Z : Config N | PredictionGoodRow C α T f χ row flow s N Z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hEq : {Z : Config 0 | PredictionGoodRow C α T f χ row flow s 0 Z} =
        Set.univ := by
      ext Z
      constructor
      · intro _; exact Set.mem_univ Z
      · intro _ j i; exact Fin.elim0 i
    rw [hEq]
    exact MeasurableSet.univ
  · exact RieszChaos.ProofsB.S10.M1.measurableSet_PredictionGoodRow C hα hf hχ
      row hrow flow hs hN

lemma goodIndRow_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}) :
    Measurable (goodIndRow α T f χ row flow s N) := by
  classical
  unfold goodIndRow
  exact Measurable.ite hmeas measurable_const measurable_const

lemma goodIndRow_mul_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z})
    {F : Config N → ℝ} (hF : Integrable F (productLaw f s N)) :
    Integrable (fun Z => goodIndRow α T f χ row flow s N Z * F Z)
      (productLaw f s N) := by
  have hgm : AEStronglyMeasurable (goodIndRow α T f χ row flow s N)
      (productLaw f s N) :=
    (goodIndRow_measurable hmeas).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂(productLaw f s N),
      ‖goodIndRow α T f χ row flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (goodIndRow_mem_Icc Z).1]
    exact (goodIndRow_mem_Icc Z).2
  have := hF.bdd_mul hgm hb
  refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
  ring

lemma one_sub_goodIndRow_mul_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z})
    {F : Config N → ℝ} (hF : Integrable F (productLaw f s N)) :
    Integrable (fun Z => (1 - goodIndRow α T f χ row flow s N Z) * F Z)
      (productLaw f s N) := by
  have hgm : AEStronglyMeasurable
      (fun Z : Config N => 1 - goodIndRow α T f χ row flow s N Z)
      (productLaw f s N) :=
    (measurable_const.sub (goodIndRow_measurable hmeas)).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂(productLaw f s N),
      ‖1 - goodIndRow α T f χ row flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    have h := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have := hF.bdd_mul hgm hb
  refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
  ring

/-- The legacy two-row good event implies the one-row good event at every
sign row, hence `goodInd ≤ goodIndRow`. -/
lemma goodInd_le_goodIndRow {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (Z : Config N) :
    goodInd α T f χ flow s N Z ≤ goodIndRow α T f χ row flow s N Z := by
  classical
  by_cases h : PredictionGood 1 α T f χ flow s N Z
  · have hrowgood : PredictionGoodRow 1 α T f χ row flow s N Z :=
      predictionGoodRow_of_predictionGood hrow h
    simp [goodInd, goodIndRow, h, hrowgood]
  · have hzero : goodInd α T f χ flow s N Z = 0 := by
      simp [goodInd, h]
    rw [hzero]
    exact goodIndRow_nonneg Z

end RieszChaos.ProofsB.S11
