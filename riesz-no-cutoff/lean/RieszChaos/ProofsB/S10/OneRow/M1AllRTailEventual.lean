module

public import RieszChaos.ProofsB.S10.OneRow.M1AllRRow
public import RieszChaos.ProofsB.S10.OneRow.M1TailRow

/-!
# Eventual one-row S10 all-`r` and tail bounds from the one-row S3 estimate

The conditional one-row theorems `all_r_mean_field_row_probD` and
`tail_mean_field_row_probD` use a single bad-event exponent and a one-row
`PredictionGoodRow` bad-event bound.  Here that bound is discharged directly
from `prediction_good_probability_row` (`S3/GoodRowMain.lean`), which holds
for the same fixed row with `(row.d) ≤ 2 - α` and no
`α ≤ maxSubcriticalAlpha`.  The analytic moment inputs are packaged in
`S10RowMomentInputs`; the `r = 0` mean bound needed by `all_r_mean` enters as
an explicit eventual hypothesis (the pending one-row `S9` adapter fields).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10

/-- Eventual one-row `all_r_mean` bound with the bad-event probability
discharged from `prediction_good_probability_row` at the single exponent used
in the proof. -/
theorem all_r_mean_field_row_eventually
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {η C0 : ℝ}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n)
    (hC0 : 0 ≤ C0)
    (hmom : S10RowMomentInputs α T f χ row flow n s η)
    (hB0_ev : ∀ᶠ N : ℕ in atTop, ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
      Integrable (allRB0WMean α χ row N flow s i j) (productLaw f s N) ∧
      (∫ Z, allRB0WMean α χ row N flow s i j Z ∂(productLaw f s N)) ≤
        C0 * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) :
    ∀ᶠ N : ℕ in atTop, ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
      ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
        (∫ Z, allRPowMean α χ row N flow s i j r Z ∂(productLaw f s N)) ≤
          (C0 + 1) * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  obtain ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔη, hTailExp, hWb_ev, hΔ_ev⟩ := hmom
  have hscalar_ev : ∀ᶠ N : ℕ in atTop,
      allRScalarSmall row N n 1 η Cm p :=
    allRScalarSmall_eventually row hrow hn (by norm_num : (0 : ℝ) ≤ 1) hCm hp1
  let Dall : ℝ := (allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3) * (p / (p - 1))
  have hprob_ev : ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-Dall) :=
    prediction_good_probability_row hα hrow hd2 hbase hframe hχ hs Dall
  have hsprof : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hbase.hT.le]⟩
  filter_upwards [hWb_ev, hB0_ev, hscalar_ev, hprob_ev,
    eventually_ge_atTop (1 : ℕ)] with N hWbN hB0N hscalarN hprobN hNge
  intro hN i j hij
  have hμ : IsProbabilityMeasure (productLaw f s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  have hGmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    measurableSet_PredictionGoodRow 1 hα hbase.toC2 hχ row hrow flow hs hN
  intro r hr2 hrn
  exact all_r_mean_field_row_probD
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (s := s) (N := N) (i := i) (j := j) (η := η)
    (C0 := C0) (Cg := 1) (Cm := Cm) (p := p)
    hμ hframe hrow hN hn hs hC0 (by norm_num : (0 : ℝ) < 1)
    hGmeas hprobN (hB0N hN i j hij).1 (hB0N hN i j hij).2
    hp1 hCm (hWbN i j hij).1 (hWbN i j hij).2 hscalarN r hr2 hrn

/-- Eventual one-row tail bound with the bad-event probability discharged
from `prediction_good_probability_row` at the single exponent used in the
proof. -/
theorem tail_mean_field_row_eventually
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {η : ℝ}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n)
    (hmom : S10RowMomentInputs α T f χ row flow n s η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
      (∫ Z, allRTailMean α χ row N flow s i j n Z ∂(productLaw f s N)) ≤
        2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
  classical
  obtain ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔη, hTailExp, hWb_ev, hΔ_ev⟩ := hmom
  have hscalar_ev : ∀ᶠ N : ℕ in atTop,
      allRTailScalarSmall row N n 1 η Cm p CΔ KΔ :=
    allRTailScalarSmall_eventually row hrow hn (by norm_num : (0 : ℝ) ≤ 1)
      hCm hp1 hCΔ hTailExp hKΔη
  let Dtail : ℝ := (allRBadExp row * (n : ℝ) + |η| + 3) * (p / (p - 1))
  have hprob_ev : ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-Dtail) :=
    prediction_good_probability_row hα hrow hd2 hbase hframe hχ hs Dtail
  have hsprof : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hbase.hT.le]⟩
  filter_upwards [hΔ_ev, hscalar_ev, hprob_ev,
    eventually_ge_atTop (1 : ℕ)] with N hΔN hscalarN hprobN hNge
  intro hN i j hij
  have hμ : IsProbabilityMeasure (productLaw f s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  have hGmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    measurableSet_PredictionGoodRow 1 hα hbase.toC2 hχ row hrow flow hs hN
  have hΔint : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
      (productLaw f s N) := (hΔN i j hij).1
  have hTailInt : Integrable (allRTailMean α χ row N flow s i j n)
      (productLaw f s N) :=
    int_tail_S10RowInputs (χ := χ) hbase hframe hrow hN hn hs hΔint
  exact tail_mean_field_row_probD
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (s := s) (N := N) (i := i) (j := j) (η := η)
    (Cg := 1) (Cm := Cm) (p := p) (CΔ := CΔ) (KΔ := KΔ)
    hμ hframe hrow hN hn hs (by norm_num : (0 : ℝ) < 1)
    hGmeas hprobN hΔint (hΔN i j hij).2.1 (hΔN i j hij).2.2.1
    (hΔN i j hij).2.2.2 hTailInt hp1 hCm hscalarN

end RieszChaos.ProofsB.S10.M1
