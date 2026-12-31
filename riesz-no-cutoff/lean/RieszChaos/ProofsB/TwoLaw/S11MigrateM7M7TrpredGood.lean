module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11Migrate.M7.M7TrpredGood
public import RieszChaos.ProofsB.TwoLaw.S10RowControlUniform
public import RieszChaos.ProofsB.TwoLaw.S9RowUniformAdapter

/-! Version for two laws of
`RieszChaos.ProofsB.S11Migrate.M7.M7TrpredGood`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.RowS9
open RieszChaos.ProofsB.S10Corrected

theorem m7_eq_trpred_good_row_uniform_JK_gen {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRowUniform_gen lawD α T f χ row flow)
    {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (c K : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        i ≠ j →
        PredictionGoodRow C α T f χ row flow s N Z →
        M7VariationInputJK c K α T f χ row flow n s N i j Z C0 C0' →
        M7VariationInputJK c K α T f χ row flow n s N j i Z C0 C0' →
        (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          variationSize
              (testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
            2 * m7TrpredRHSJK c K α T f χ row flow n s N i j Z C0 +
              ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          variationSize
              (testedVariationTs α T χ row flow.Φ n s N j i j n u Z) u ≤
            2 * m7TrpredRHSJK c K α T f χ row flow n s N j i Z C0 +
              ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z j‖) := by
  intro C0 C0' hC0'
  obtain ⟨Ko, hKo0, hKo⟩ := predictionRowSum_J_good_row_uniform_gen (lawD := lawD) hC hS9 0
  let Krow : ℝ := K * Ko
  have hKrow0 : 0 ≤ Krow := mul_nonneg hK hKo0
  have hKC : 0 ≤ Krow * C := mul_nonneg hKrow0 hC
  filter_upwards [eventually_rowJ_le_half_and_tail (row := row) hrow hKC hC0'
      hn hexp, eventually_ge_atTop (1 : ℕ)] with N htailN hN
  intro s hs i j Z hij hgood hS5i hS5j
  have hrowJ_le : ∀ (a b : Fin N),
      predictionRowSum
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet a b) a ≤
        Krow * (C * predictionTarget row N 0) := by
    intro a b
    rw [m7_predictionRowSum_JK]
    have hJle := hKo N hN a b s hs Z hgood
    rw [predictionRadii_zero row N] at hJle
    calc K * predictionRowSum
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
            flow.Φ s k p Z) (predictionIndexSet a b) a
        ≤ K * (Ko * (C * predictionTarget row N 0)) :=
            mul_le_mul_of_nonneg_left hJle hK
      _ = Krow * (C * predictionTarget row N 0) := by
            dsimp only [Krow]; ring
  have hrowJ_nn : ∀ (a b : Fin N),
      0 ≤ predictionRowSum
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet a b) a := by
    intro a b
    unfold predictionRowSum
    refine Finset.sum_nonneg fun k hk => ?_
    exact predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s a k Z
  constructor
  · have hcond := htailN _ (hrowJ_nn i j) (hrowJ_le i j)
    intro u hu
    exact m7_trpred_of_variation hrow hN hn hK hc hS5i hcond.1 hcond.2 u hu
  · have hcond := htailN _ (hrowJ_nn j i) (hrowJ_le j i)
    intro u hu
    have hsw := m7_trpred_of_variation (row := row) (flow := flow)
      (n := n) (s := s) (N := N) (i := j) (j := i) (Z := Z)
      hrow hN hn hK hc hS5j hcond.1 hcond.2 u hu
    have hcomm := m7_testedVariationTs_comm (α := α) (T := T) (χ := χ)
      (row := row) (Φ := flow.Φ) n s N j i j n u Z
    simpa [hcomm] using hsw

theorem m7_eq_trpred_good_row_uniform_JK_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (c K : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        i ≠ j →
        PredictionGoodRow C α T f χ row flow s N Z →
        M7VariationInputJK c K α T f χ row flow n s N i j Z C0 C0' →
        M7VariationInputJK c K α T f χ row flow n s N j i Z C0 C0' →
        (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          variationSize
              (testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
            2 * m7TrpredRHSJK c K α T f χ row flow n s N i j Z C0 +
              ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          variationSize
              (testedVariationTs α T χ row flow.Φ n s N j i j n u Z) u ≤
            2 * m7TrpredRHSJK c K α T f χ row flow n s N j i Z C0 +
              ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z j‖) :=
  m7_eq_trpred_good_row_uniform_JK_gen (lawD := lawD) hC hrow
    (s9JInputRowUniform_proved_gen hbase hframe hχ hrow hα hd2) hn hexp c K hK hc

end RieszChaos.ProofsB.S11Migrate.M7
