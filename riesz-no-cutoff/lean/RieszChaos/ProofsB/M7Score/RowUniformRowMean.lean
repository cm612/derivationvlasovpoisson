module

public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S10.OneRow.M1UniformAssemblyRow
public import RieszChaos.ProofsB.S10.OneRow.M1MomentAssembly

/-!
# Uniform one-row `row_mean` field

Uniform-in-time form of `eq:row_of_rowInputs` in the exact shape of
`S11InputRow.row_mean`, derived from the already-proved uniform S10 assembly
`eq_row_of_components_row_uniform_large_n`.  No proof of the S10 estimate is
reopened; only the irrelevant `1 ≤ N` hypothesis is removed using the
vacuity of `i ≠ j` for `N ≤ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.M1
open RieszChaos.ProofsB.S11

/-- For `N ≤ 1`, there are no two distinct indices in `Fin N`. -/
lemma eq_of_not_one_le_fin {N : ℕ} (hN : ¬ 1 ≤ N) (i j : Fin N) : i = j := by
  have h : N = 0 ∨ N = 1 := by omega
  rcases h with rfl | rfl
  · exact Fin.elim0 i
  · fin_cases i
    fin_cases j
    rfl

/-- Uniform-in-`s` one-row `row_mean` bound for any `n ≥ n₀`, with the
constants of the official S10 uniform assembly. -/
theorem row_mean_row_uniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hC0 : 0 ≤ C0) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (_hn : 2 ≤ n),
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
          (signH row N) ^ 2 *
              (∫ Z : Config N,
                predictionRowMean (predictionIndexSet i j)
                  (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
                  ∂(productLaw f s N)) ≤
            ((n : ℝ) + C0) * C * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
                (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
                (N : ℝ)⁻¹) := by
  obtain ⟨n₀, hn3, htail⟩ := exists_nat_tailExp row hrow
  refine ⟨n₀, hn3, fun n hn hn2 => ?_⟩
  intro η hη
  obtain ⟨C, hC0', hev⟩ :=
    eq_row_of_components_row_uniform (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (η := η)
      hbase hframe hχ hrow hα hd2 hn2 hη (htail n hn) C0 hC0
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hev] with N hNev
  intro s hs i j hij
  by_cases hN : 1 ≤ N
  · exact hNev s hs hN i j hij
  · have hijeq : i = j := eq_of_not_one_le_fin hN i j
    exact absurd hij (by simp [hijeq])

/-- Field-shaped uniform `row_mean` for a fixed `n` satisfying the standard
tail-exponent condition. -/
theorem row_mean_row_field_of_tailExp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hn : 2 ≤ n)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (hC0 : 0 ≤ C0) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        (signH row N) ^ 2 *
            (∫ Z : Config N,
              predictionRowMean (predictionIndexSet i j)
                (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
                ∂(productLaw f s N)) ≤
          ((n : ℝ) + C0) * C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
  intro η hη
  obtain ⟨C, hC0', hev⟩ :=
    eq_row_of_components_row_uniform (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (η := η)
      hbase hframe hχ hrow hα hd2 hn hη hTailExp C0 hC0
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hev] with N hNev
  intro s hs i j hij
  by_cases hN : 1 ≤ N
  · exact hNev s hs hN i j hij
  · have hijeq : i = j := eq_of_not_one_le_fin hN i j
    exact absurd hij (by simp [hijeq])

end RieszChaos.ProofsB.S11RowMigrate
