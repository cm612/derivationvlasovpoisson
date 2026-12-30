module

public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformAssemble
public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMomentDefs
public import RieszChaos.ProofsB.S10.RowControlUniform
public import RieszChaos.ProofsB.S10.OneRow.M1MomentDefs
public import RieszChaos.ProofsB.S9.RowUniformAdapter

/-!
# Uniform-in-`s` one-row S10 `r = 1` mean bound from official hypotheses
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10.RowS9

/-- Uniform-in-`s` one-row `r = 1` mean bound with official hypotheses only
(no `α ≤ maxSubcriticalAlpha`, no both-row `S9JInput`, no both-row
`PredictionGood`). -/
theorem B1B0W_mean_proved_row_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (hN : 1 ≤ N) (i j : Fin N),
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  intro η hη
  have hS9 : S9JInputRowUniform α T f χ row flow :=
    s9JInputRowUniform_proved hbase hframe hχ hrow hα hd2
  have hmom : RieszChaos.ProofsB.S10.M1.R1MomentInputUniform α T f χ row flow :=
    RieszChaos.ProofsB.S10.M1.R1MomentInput_uniform_of_hd2 hbase hframe hχ hrow hα hd2
  obtain ⟨C, hC0, hCev⟩ := B1B0W_mean_proved_of_moment_row_uniform
    hbase hframe hχ hrow hα hd2 hS9 hmom η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hN
  intro s hs hN1 i j
  exact hN s hs i j

end RieszChaos.ProofsB.S10.R1

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10 RieszChaos.ProofsB.S10.R1

/-- Uniform-in-`s` form of the three S9-consuming mean-row fields of
`S10RowInputs` (`B1W_mean`, `B0W_mean`, `B1B0W_mean`): a single constant and
a single eventual threshold in `N` serve every `s ∈ [0,T]`, every `i j`
and every `N ≥ 1`. -/
theorem s10RowR0R1RowInputs_uniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N),
        (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
          ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) ∧
        (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
          ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) ∧
        (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (predictionBStar
              (predictionJMatrix row N (signB row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
          ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C0, hC00, hC0ev⟩ :=
    RieszChaos.ProofsB.S10.RowS9.s10RowInputsR0_eventually_row_uniform_proved
      hbase hframe hχ hrow hα hd2 η hη
  obtain ⟨C1, hC10, hC1ev⟩ :=
    RieszChaos.ProofsB.S10.R1.B1B0W_mean_proved_row_uniform
      (f := f) (χ := χ) (flow := flow) (row := row)
      hbase hframe hχ hrow hα hd2 η hη
  refine ⟨max C0 C1, le_max_of_le_left hC00, ?_⟩
  filter_upwards [hC0ev, hC1ev] with N hC0N hC1N
  intro s hs hN i j
  have hR0 := hC0N s hs hN i j
  have hB := hC1N s hs hN i j
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
  have hB := hB
  have hBnn : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
      (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    positivity
  have hnn : 0 ≤ C0 := hC00
  have hnn1 : 0 ≤ C1 := hC10
  refine ⟨?_, ?_, ?_⟩
  · calc (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N))
        ≤ C0 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          hR0.B1W_mean
      _ ≤ max C0 C1 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hBnn
          exact le_max_left _ _
  · calc (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N))
        ≤ C0 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          hR0.B0W_mean
      _ ≤ max C0 C1 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hBnn
          exact le_max_left _ _
  · calc (∫ Z, predictionRowMean (predictionIndexSet i j)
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
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := hB
      _ ≤ max C0 C1 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hBnn
          exact le_max_right _ _

/-- Fixed-time corollary of `s10RowR0R1RowInputs_uniform_proved`. -/
theorem s10RowR0R1RowInputs_proved_of_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ S10RowR0R1RowInputs α T f χ row flow s C η := by
  obtain ⟨C, hC0, hCev⟩ := s10RowR0R1RowInputs_uniform_proved
    hbase hframe hχ hrow hα hd2 (η := η) hη
  refine ⟨C, hC0, ?_, ?_, ?_⟩
  · filter_upwards [hCev] with N hN
    intro hN1 i j
    exact (hN s hs hN1 i j).1
  · filter_upwards [hCev] with N hN
    intro hN1 i j
    exact (hN s hs hN1 i j).2.1
  · filter_upwards [hCev] with N hN
    intro hN1 i j
    have h := (hN s hs hN1 i j).2.2
    simpa [r1RowMean] using h

end RieszChaos.ProofsB.S10.M1
