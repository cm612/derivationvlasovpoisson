module

public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Bounds01
public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core
public import RieszChaos.ProofsB.S11.Weighted.Weighted
public import RieszChaos.ProofsB.S11.Weighted.WeightedShell


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace


namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7


lemma m7rf_ofReal_fiberGoodSingle_mul_ball_indicator
    {l α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {ζ : Pos} {c : ℝ} (z : Phase) :
    ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ({z' : Phase | ‖position z' - ζ‖ ≤ c}).indicator (fun _ => (1 : ℝ≥0∞)) z =
      ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
        (({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | ‖position z' - ζ‖ ≤ c}).indicator
            (fun _ => (1 : ℝ≥0∞)) z) := by
  by_cases hG : fiberGoodRow α T f χ row flow n s N i j Z z
  · by_cases hB : ‖position z - ζ‖ ≤ c
    · have hmem1 : z ∈ {z' : Phase | ‖position z' - ζ‖ ≤ c} := hB
      have hmem2 : z ∈ ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | ‖position z' - ζ‖ ≤ c}) := ⟨hG, hB⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
    · have hnot1 : z ∉ {z' : Phase | ‖position z' - ζ‖ ≤ c} := hB
      have hnot2 : z ∉ ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | ‖position z' - ζ‖ ≤ c}) := fun h => hB h.2
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  · have hz0 : m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z = 0 :=
      m7rf_fiberGoodSingle_eq_zero_of_not_mem hG
    simp [hz0]

end RieszChaos.ProofsB.S11
