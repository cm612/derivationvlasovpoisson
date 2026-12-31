module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.RowUniformSoft
public import RieszChaos.ProofsB.TwoLaw.S11FieldsSoftRegularCore

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.RowUniformSoft`:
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

theorem soft_regular_row_uniform_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j →
      (∀ Z : Config N, 0 ≤ sourceRow α χ row N i j Z) ∧
      Measurable (fun Z : Config N => sourceRow α χ row N i j Z) ∧
      Integrable (fun Z : Config N => sourceRow α χ row N i j Z) (productLaw (lawN N) s N) ∧
      (∀ (W : Config N) (z : Phase),
        sourceRow α χ row N i j (Function.update W j z) = sourceRow α χ row N i j W) ∧
      (∀ Z : Config N, 0 ≤ trpredSoft α f χ row N flow.Φ s n i j Z C0) ∧
      Measurable (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0) ∧
      Integrable (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0)
        (productLaw (lawN N) s N) ∧
      (∀ (W : Config N) (z : Phase),
        trpredSoft α f χ row N flow.Φ s n i j (Function.update W j z) C0 =
          trpredSoft α f χ row N flow.Φ s n i j W C0) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro s hs i j hij
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z
    exact m2_sourceRow_nonneg α χ row hN i j Z
  · exact m2_sourceRow_measurable α hχ row N i j
  · exact m2_integrable_sourceRow_gen hbase hχ hrow hα hα2 hs hN i j
  · intro W z
    exact m2_sourceRow_update_of_ne hij W z
  · intro Z
    exact m2_trpredSoft_nonneg (flow := flow) (n := n) (Z := Z) hrow hN hC0
  · exact m2_trpredSoft_measurable_gen hbase.toGPath hχ hrow hN hs i j C0
  · exact m2_trpredSoft_integrable_gen hbase hframe hχ hrow hα hα2 hs hN i j C0
  · intro W z
    exact m2_trpredSoft_update_of_ne hij W z C0

end RieszChaos.ProofsB.S11RowMigrate
