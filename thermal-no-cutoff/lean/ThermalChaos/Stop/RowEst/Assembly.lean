module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Stop.RowEst.Marks
public import ThermalChaos.Stop.RowEst.Moment
public import ThermalChaos.Stop.RowEst.Small
public import ThermalChaos.Stop.RowEst.Smooth

/-! Gate E2b, block A, row estimate: assembly of the three parts (plan `row_estimate_of_plan`).
Proof file for the frozen statement `row_estimate` of `ThermalChaos/Stop/Rows.lean`
(the statement is not imported here, to respect the import chain). -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Finset
open scoped ENNReal

/-- A2 (`row_estimate`), proved: the three parts of `RowEstimate` for all small `a`. -/
theorem row_estimate_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → RowEstimate g β Cρ a := by
  obtain ⟨a₁, h1, h1', hr1⟩ := row1_small_a g hg β Cρ hβ hCρ
  obtain ⟨a₂, h2, hr2⟩ := row2_small_a g hg Cρ hCρ
  refine ⟨min a₁ a₂, lt_min h1 h2, lt_of_le_of_lt (min_le_left _ _) h1', fun a ha haA => ?_⟩
  have ha1 : a ≤ a₁ := haA.trans (min_le_left _ _)
  have ha2 : a ≤ a₂ := haA.trans (min_le_right _ _)
  have haL : a < 1/16 := lt_of_le_of_lt ha1 h1'
  unfold RowEstimate
  exact ⟨ha, haL, hr1 a ha ha1, hr2 a ha ha2, row3_all_a g hg Cρ hCρ a ha haL⟩

end ThermalChaos.StopProofs
