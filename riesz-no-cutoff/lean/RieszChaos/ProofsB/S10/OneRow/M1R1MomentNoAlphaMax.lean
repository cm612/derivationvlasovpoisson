module

public import RieszChaos.ProofsB.S10.OneRow.M1R1MomentBound

/-!
# The `r = 1` analytic moment input without `α ≤ maxSubcriticalAlpha`

The scale hypothesis `(row.d : ℝ) ≤ 2 - α` implies `α ≤ 2`, so the core
pair-moment estimate discharges `R1MomentInput` without the old subcritical
cap or the unused `S9JInput` hypothesis.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos RieszChaos.ProofsB
open RieszChaos.ProofsB.S10.R1

/-- The analytic `r = 1` moment input under the official one-row scale
hypothesis. -/
theorem R1MomentInput_proved_of_hd2
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    R1MomentInput α T f χ row flow s := by
  have hrow_d0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  exact R1MomentInput_proved_of_le_two hbase hframe hχ hrow hα
    (by linarith) hs

end RieszChaos.ProofsB.S10.M1
