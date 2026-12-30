module

public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMoment

/-!
# Uniform-in-`s` analytic moment input bundle
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos RieszChaos.ProofsB
open RieszChaos.ProofsB.S10.R1

/-- Uniform-in-`s` analytic moment input: a single pair `(Cm, M)` bounds the
`L^{4/3}` `lintegral` of the `r = 0` mean row for all `s ∈ [0,T]`, all
`i, j`, and all large `N`. -/
def R1MomentInputUniform (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) : Prop :=
  ∃ Cm M : ℝ, 0 ≤ Cm ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
      ∫⁻ Z : Config N,
        ENNReal.ofReal ((rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ))
        ∂(productLaw f s N) ≤ ENNReal.ofReal (Cm * (N : ℝ) ^ M)

/-- The uniform moment input under the official one-row scale hypothesis. -/
theorem R1MomentInput_uniform_of_hd2
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    R1MomentInputUniform α T f χ row flow := by
  have hrow_d0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  exact R1MomentInput_uniform_of_le_two hbase hframe hχ hrow hα (by linarith)

end RieszChaos.ProofsB.S10.M1
