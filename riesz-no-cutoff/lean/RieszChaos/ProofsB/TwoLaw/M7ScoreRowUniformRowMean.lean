module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.RowUniformRowMean
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1UniformAssemblyRow

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.RowUniformRowMean`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.M1
open RieszChaos.ProofsB.S11

theorem row_mean_row_field_of_tailExp_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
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
                ∂(productLaw (lawN N) s N)) ≤
          ((n : ℝ) + C0) * C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
  intro η hη
  obtain ⟨C, hC0', hev⟩ :=
    eq_row_of_components_row_uniform_gen (α := α) (T := T) (f := f) (χ := χ)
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
