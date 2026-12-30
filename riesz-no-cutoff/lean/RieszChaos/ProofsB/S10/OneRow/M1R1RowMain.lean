module

public import RieszChaos.ProofsB.S10.OneRow.M1R1RowAssemble
public import RieszChaos.ProofsB.S10.OneRow.M1R1MomentNoAlphaMax
public import RieszChaos.ProofsB.S10.RowControlUniform
public import RieszChaos.ProofsB.S10.OneRow.M1MomentDefs
public import RieszChaos.ProofsB.S9.RowUniformAdapter

/-!
# One-row S10 `r = 1` mean bound from official hypotheses

`B1B0W_mean_proved_row` and `s10RowR0R1RowInputs_proved` eliminate all
remaining analytic hypotheses: the `S9JInputRow` is obtained from
`s9JInputRowUniform_proved`, the good-event probability from
`prediction_good_probability_row`, the moment input from
`R1MomentInput_proved_of_hd2`, and the two `r = 0` mean fields from
`s10RowInputsR0_eventually_row_uniform_proved`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10.RowS9

/-- One-row `r = 1` mean bound with official hypotheses only (no
`α ≤ maxSubcriticalAlpha`, no both-row `S9JInput`, no both-row
`PredictionGood`).  The `S9JInputRow` is obtained from the proved uniform
one-row S9 adapter, and the moment input from
`R1MomentInput_proved_of_hd2`. -/
theorem B1B0W_mean_proved_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ i j : Fin N,
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  intro η hη
  have hS9 : S9JInputRow α T f χ row flow s :=
    S9JInputRow.of_uniform (s9JInputRowUniform_proved hbase hframe hχ hrow hα hd2) hs
  have hmom : R1MomentInput α T f χ row flow s :=
    RieszChaos.ProofsB.S10.M1.R1MomentInput_proved_of_hd2 hbase hframe hχ hrow hα hd2 hs
  exact B1B0W_mean_proved_of_moment_row hbase hframe hχ hrow hα hd2 hs hS9 hmom η hη

end RieszChaos.ProofsB.S10.R1

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10 RieszChaos.ProofsB.S10.R1

/-- All three S9-consuming mean-row fields of `S10RowInputs`
(`B1W_mean`, `B0W_mean`, `B1B0W_mean`) from the official hypotheses, for
one fixed row with `(row.d : ℝ) ≤ 2 - α`.  The two `r = 0` fields come
from `s10RowInputsR0_eventually_row_uniform_proved`; the `r = 1` field is
`B1B0W_mean_proved_row`. -/
theorem s10RowR0R1RowInputs_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ S10RowR0R1RowInputs α T f χ row flow s C η := by
  obtain ⟨C0, hC00, hC0ev⟩ :=
    RieszChaos.ProofsB.S10.RowS9.s10RowInputsR0_eventually_row_uniform_proved
      hbase hframe hχ hrow hα hd2 η hη
  obtain ⟨C1, hC10, hC1ev⟩ :=
    RieszChaos.ProofsB.S10.R1.B1B0W_mean_proved_row
      (f := f) (χ := χ) (flow := flow) (row := row)
      hbase hframe hχ hrow hα hd2 hs η hη
  refine ⟨max C0 C1, le_max_of_le_left hC00, ?_, ?_, ?_⟩
  · filter_upwards [hC0ev] with N hC0N
    intro hN i j
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (Nat.zero_lt_of_lt hN)
    have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
    have hB : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹ := by
      have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
        Real.rpow_nonneg (signB_pos' row hN).le _
      positivity
    calc (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
          ∂(productLaw f s N))
          ≤ C0 * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
            (hC0N s hs hN i j).B1W_mean
        _ ≤ max C0 C1 * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hB
            exact le_max_left _ _
  · filter_upwards [hC0ev] with N hC0N
    intro hN i j
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (Nat.zero_lt_of_lt hN)
    have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
    have hB : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹ := by
      have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
        Real.rpow_nonneg (signB_pos' row hN).le _
      positivity
    calc (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
          ∂(productLaw f s N))
          ≤ C0 * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
            (hC0N s hs hN i j).B0W_mean
        _ ≤ max C0 C1 * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hB
            exact le_max_left _ _
  · filter_upwards [hC1ev] with N hC1N
    intro hN i j
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (Nat.zero_lt_of_lt hN)
    have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
    have hB : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹ := by
      have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
        Real.rpow_nonneg (signB_pos' row hN).le _
      positivity
    calc (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (predictionBStar
              (predictionJMatrix row N (signB row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
          ∂(productLaw f s N))
          = (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) := rfl
        _ ≤ C1 * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
            hC1N i j
        _ ≤ max C0 C1 * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hB
            exact le_max_right _ _

end RieszChaos.ProofsB.S10.M1
