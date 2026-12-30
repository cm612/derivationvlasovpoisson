module

public import RieszChaos.ProofsB.S11Migrate.M7.M7Trpred
public import RieszChaos.ProofsB.S10.RowControlUniform

/-!
# m7: uniform one-row `eq:trpred` from the corrected variation structure

Lifts `m7_trpred_of_variation` to the official one-row good event
`PredictionGoodRow 1` and the uniform one-row S9 input
`S9JInputRowUniform`, uniformly in `s ∈ [0,T]`, for both tested endpoints.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.RowS9
open RieszChaos.ProofsB.S10Corrected

lemma m7_predictionIndexSet_comm {N : ℕ} (i j : Fin N) :
    predictionIndexSet i j = predictionIndexSet j i := by
  ext k
  rw [mem_predictionIndexSet, mem_predictionIndexSet]
  tauto

lemma m7_backgroundPath_comm {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) :
    ∀ (t : ℕ) (k : Fin N) (r : ℝ) (Z : Config N),
      backgroundPath α χ row Φ n s N i j t k r Z =
        backgroundPath α χ row Φ n s N j i t k r Z := by
  intro t
  induction t with
  | zero =>
      intro k r Z
      simp [backgroundPath]
  | succ t ih =>
      intro k r Z
      by_cases hk : k = i ∨ k = j
      · have hk' : k = j ∨ k = i := by tauto
        simp [backgroundPath, hk, hk']
      · have hk' : ¬ (k = j ∨ k = i) := by tauto
        simp only [backgroundPath, dif_neg hk, dif_neg hk']
        congr 1
        funext r
        congr 1
        rw [show (predictionIndexSet i j).erase k =
          (predictionIndexSet j i).erase k from
          congrArg (fun s : Finset (Fin N) => s.erase k) (m7_predictionIndexSet_comm i j)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ih k r Z, ih p r Z]

lemma m7_testedPath_comm {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j start : Fin N) :
    ∀ (t : ℕ) (r : ℝ) (Z : Config N),
      testedPath α χ row Φ n s N i j start t r Z =
        testedPath α χ row Φ n s N j i start t r Z := by
  intro t
  induction t with
  | zero =>
      intro r Z
      simp [testedPath]
  | succ t ih =>
      intro r Z
      simp only [testedPath]
      congr 1
      funext r
      congr 1
      rw [show predictionIndexSet i j = predictionIndexSet j i from
        m7_predictionIndexSet_comm i j]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ih r Z, m7_backgroundPath_comm Φ n s N i j n k r Z]

lemma m7_testedVariationTs_comm {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j start : Fin N) (t : ℕ) (u : ℝ) (Z : Config N) :
    testedVariationTs α T χ row Φ n s N i j start t u Z =
      testedVariationTs α T χ row Φ n s N j i start t u Z := by
  unfold testedVariationTs mathcalTs
  have hfun : (fun σ r Z' => testedPath α χ row Φ n σ N i j start t r Z') =
      fun σ r Z' => testedPath α χ row Φ n σ N j i start t r Z' := by
    funext σ r Z'
    exact m7_testedPath_comm Φ n σ N i j start t r Z'
  rw [hfun]

lemma m7_predictionRowSum_JK (K : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (I : Finset (Fin N)) (i : Fin N)
    (Z : Config N) :
    predictionRowSum
        (fun k p => predictionJK K row N lval Φ s k p Z) I i =
      K * predictionRowSum
        (fun k p => RieszChaos.ProofsB.S10.predictionJ row N lval Φ s k p Z) I i := by
  unfold predictionRowSum predictionJK
  rw [Finset.mul_sum]

/-- Corrected-space-time one-row good-event `eq:trpred`, uniform in time,
for both tested endpoints, from `M7VariationInputJK c K`. -/
theorem m7_eq_trpred_good_row_uniform_JK
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRowUniform α T f χ row flow)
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
  obtain ⟨Ko, hKo0, hKo⟩ := predictionRowSum_J_good_row_uniform hC hS9 0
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

/-- Official-hypothesis form of `m7_eq_trpred_good_row_uniform_JK`. -/
theorem m7_eq_trpred_good_row_uniform_JK_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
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
  m7_eq_trpred_good_row_uniform_JK hC hrow
    (s9JInputRowUniform_proved hbase hframe hχ hrow hα hd2) hn hexp c K hK hc

end RieszChaos.ProofsB.S11Migrate.M7
