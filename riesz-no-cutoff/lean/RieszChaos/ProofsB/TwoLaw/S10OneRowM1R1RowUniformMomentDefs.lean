module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMomentDefs
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1R1RowUniformMoment

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMomentDefs`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos RieszChaos.ProofsB
open RieszChaos.ProofsB.S10.R1

def R1MomentInputUniform_gen (lawN : ℕ → ℝ → Phase → ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) : Prop :=
  ∃ Cm M : ℝ, 0 ≤ Cm ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
      ∫⁻ Z : Config N,
        ENNReal.ofReal ((rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ))
        ∂(productLaw (lawN N) s N) ≤ ENNReal.ofReal (Cm * (N : ℝ) ^ M)

theorem R1MomentInput_uniform_of_hd2_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    R1MomentInputUniform_gen lawN α T f χ row flow := by
  have hrow_d0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  exact R1MomentInput_uniform_of_le_two_gen hbase hframe hχ hrow hα (by linarith)

end RieszChaos.ProofsB.S10.M1
