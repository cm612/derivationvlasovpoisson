module

public import RieszChaos.ProofsB.S11.Fields.SoftRegularCore
public import RieszChaos.ProofsB.S11.Fields.TinyDelta

/-!
# m2: the `soft_regular` field of `S11Input`/`S11InputC`

Unconditional proof of the `soft_regular` field, using only the
hypotheses of the frozen `eq:transcost` statement.  No S9, B4, or S5
uniformity hypothesis is used.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

theorem m2_soft_regular_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      (∀ Z : Config N, 0 ≤ sourceRow α χ row N i j Z) ∧
      Measurable (fun Z : Config N => sourceRow α χ row N i j Z) ∧
      Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
        (productLaw f s N) ∧
      (∀ (W : Config N) (z : Phase),
        sourceRow α χ row N i j (Function.update W j z) =
          sourceRow α χ row N i j W) ∧
      (∀ Z : Config N, 0 ≤ trpredSoft α f χ row N flow.Φ s n i j Z C0) ∧
      Measurable (fun Z : Config N =>
        trpredSoft α f χ row N flow.Φ s n i j Z C0) ∧
      Integrable (fun Z : Config N =>
        trpredSoft α f χ row N flow.Φ s n i j Z C0)
        (productLaw f s N) ∧
      (∀ (W : Config N) (z : Phase),
        trpredSoft α f χ row N flow.Φ s n i j (Function.update W j z) C0 =
          trpredSoft α f χ row N flow.Φ s n i j W C0) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro i j hij
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z
    exact m2_sourceRow_nonneg α χ row hN i j Z
  · exact m2_sourceRow_measurable α hχ row N i j
  · exact m2_integrable_sourceRow hbase hχ hrow hα hα2 hs hN i j
  · intro W z
    exact m2_sourceRow_update_of_ne hij W z
  · intro Z
    exact m2_trpredSoft_nonneg (flow := flow) (n := n) (Z := Z) hrow hN hC0
  · exact m2_trpredSoft_measurable hbase hχ hrow hN hs i j C0
  · exact m2_trpredSoft_integrable hbase hframe hχ hrow hα hα2 hs hN i j C0
  · intro W z
    exact m2_trpredSoft_update_of_ne hij W z C0

end RieszChaos.ProofsB.S11
