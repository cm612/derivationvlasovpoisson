module

public import RieszChaos.ProofsB.S11.M2.M2RowBackground
public import RieszChaos.ProofsB.S10.OneRow.M1S10ClosureRow

/-!
# m2: `row_background` with the S10 `row_mean` field discharged

`M1S10ClosureRow.eq_row_of_components_row_proved` proves the official
`row_mean` inequality under the standing S10 hypotheses `2 ≤ n` and the
tail-exponent threshold.  Composing with `m2_row_background_proved` closes
the `row_background` field under those two extra hypotheses on `n`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

theorem m2_row_background_proved_of_n
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) (hn : 2 ≤ n)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j →
        Integrable (fun Z : Config N =>
          (∑ k ∈ predictionIndexSet i j,
            RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k))
          (productLaw f s N) ∧
        (∫ Z : Config N,
            (∑ k ∈ predictionIndexSet i j,
              RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
            ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
  refine m2_row_background_proved hbase hframe hχ hrow hα hd hs hC0 ?_
  intro η hη
  obtain ⟨C, hC, hev⟩ :=
    RieszChaos.ProofsB.S10.M1.eq_row_of_components_row_proved
      hbase hframe hχ hrow hα hd hs hn hη hTailExp C0 hC0
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hN1 hNge
  exact hN1 hNge

/-- `row_background` for all sufficiently large `n`: the S10 tail-exponent
threshold is eventually satisfied (`exists_nat_tailExp`), so the `n`-dependent
threshold is the only remaining restriction. -/
theorem m2_row_background_proved_large_n
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (_hn : 2 ≤ n),
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (i j : Fin N), i ≠ j →
          Integrable (fun Z : Config N =>
            (∑ k ∈ predictionIndexSet i j,
              RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k))
            (productLaw f s N) ∧
          (∫ Z : Config N,
              (∑ k ∈ predictionIndexSet i j,
                RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                  predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
              ∂(productLaw f s N)) ≤
            C * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
                (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
                (N : ℝ)⁻¹) := by
  obtain ⟨n₀, hn₀, htail⟩ := RieszChaos.ProofsB.S10.M1.exists_nat_tailExp row hrow
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn hn2 η hη
  exact m2_row_background_proved_of_n hbase hframe hχ hrow hα hd hs hC0 hn2
    (htail n hn) η hη

end RieszChaos.ProofsB.S11.M2
