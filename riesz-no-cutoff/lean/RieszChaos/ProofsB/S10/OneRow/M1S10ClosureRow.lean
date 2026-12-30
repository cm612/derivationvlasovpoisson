module

public import RieszChaos.ProofsB.S10.OneRow.M1R1RowMain
public import RieszChaos.ProofsB.S10.OneRow.M1S10AssemblyRow

/-!
# Fixed-time one-row S10 assembly after the final mean bounds

The three-field pending interface of `M1S10AssemblyRow` is now discharged by
`s10RowR0R1RowInputs_proved`.  These wrappers retain the original assembly
statements and do not assert the still-open uniform-in-time B2 theorem.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10

/-- Official fixed-time one-row `S10RowInputs`, with no pending mean-field
hypothesis and no `α ≤ maxSubcriticalAlpha`. -/
theorem S10RowInputs_of_components_row_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n) (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        S10RowInputs α T f χ row flow n s N i j C0 η C := by
  obtain ⟨Cr, hCr0, hR⟩ := s10RowR0R1RowInputs_proved
    hbase hframe hχ hrow hα hd2 hs hη
  exact S10RowInputs_of_components_row hbase hframe hχ hrow hα hd2 hs hn hη
    hTailExp ⟨Cr, hCr0, hR⟩ C0 hC0

/-- Official fixed-time one-row `eq:row`, with no pending mean-field
hypothesis and no `α ≤ maxSubcriticalAlpha`. -/
theorem eq_row_of_components_row_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n) (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        (signH row N) ^ 2 *
          (∫ Z, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
            ∂(productLaw f s N)) ≤
          (n + C0) * C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
  obtain ⟨Cr, hCr0, hR⟩ := s10RowR0R1RowInputs_proved
    hbase hframe hχ hrow hα hd2 hs hη
  exact eq_row_of_components_row hbase hframe hχ hrow hα hd2 hs hn hη
    hTailExp ⟨Cr, hCr0, hR⟩ C0 hC0

/-- Large-`n` fixed-time one-row `S10RowInputs`, with the tail-exponent
threshold supplied by `exists_nat_tailExp`. -/
theorem S10RowInputs_of_components_row_large_n_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hη : 0 < η)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n' : ℕ, n₀ ≤ n' → ∀ (_hn : 2 ≤ n'),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
          S10RowInputs α T f χ row flow n' s N i j C0 η C := by
  obtain ⟨Cr, hCr0, hR⟩ := s10RowR0R1RowInputs_proved
    hbase hframe hχ hrow hα hd2 hs hη
  exact S10RowInputs_of_components_row_large_n hbase hframe hχ hrow hα hd2 hs hη
    ⟨Cr, hCr0, hR⟩ C0 hC0

/-- Large-`n` fixed-time one-row `eq:row`, with no pending mean-field
hypothesis and no `α ≤ maxSubcriticalAlpha`. -/
theorem eq_row_of_components_row_large_n_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hη : 0 < η)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (_hn : 2 ≤ n),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
          (signH row N) ^ 2 *
            (∫ Z, predictionRowMean (predictionIndexSet i j)
              (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
              ∂(productLaw f s N)) ≤
            (n + C0) * C * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
                (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
                (N : ℝ)⁻¹) := by
  obtain ⟨Cr, hCr0, hR⟩ := s10RowR0R1RowInputs_proved
    hbase hframe hχ hrow hα hd2 hs hη
  exact eq_row_of_components_row_large_n hbase hframe hχ hrow hα hd2 hs hη
    ⟨Cr, hCr0, hR⟩ C0 hC0

end RieszChaos.ProofsB.S10.M1
