module

public import RieszChaos.ProofsB.M7Score.TrpredJKCompare

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11Migrate.M7

lemma m7sc_m7TrpredRHSJK_le_soft_add_bare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 c K : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (hij : i ≠ j) :
    m7TrpredRHSJK c K α T f χ row flow n s N i j Z C0 ≤
      (c + K * (max 1 (max c K)) ^ (n + 1)) *
        (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
          trpredBare α f χ row N flow.Φ s n i j Z C0) := by
  classical
  let I := predictionIndexSet i j
  let M : ℝ := max 1 (max c K)
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hV := m7sc_predictionVerrJK_le_soft_add_bare
    (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) (Z := Z) (C0 := C0) (c := c) (K := K)
    hrow hN hn hc hK hC0 hij
  have hJnn : ∀ k ∈ I, 0 ≤ predictionJ row N (signB row N) flow.Φ s i k Z :=
    fun k _ => predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hVs_nn : ∀ k ∈ I, 0 ≤ predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k :=
    fun k hk => predictionVerrSoft_nonneg hrow hN hC0 k hk
  have hVb_nn : ∀ k ∈ I, 0 ≤ predictionVerrBare α χ row N flow.Φ s n i j Z C0 k :=
    fun k hk => predictionVerrBare_nonneg hrow hN hC0 k hk
  have hSum_le : (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
        (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)) ≤
      trpredSoft α f χ row N flow.Φ s n i j Z C0 +
        trpredBare α f χ row N flow.Φ s n i j Z C0 := by
    have hRow_nn : 0 ≤ sourceRow α χ row N i j Z := by
      unfold sourceRow wbpQPair; positivity
    have hBare_nn : 0 ≤ sourceBare α i j Z := by
      unfold sourceBare wbpKPair; positivity
    have hsplit : (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
          (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)) =
        (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k) +
          (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit]
    have hsoft_eq : trpredSoft α f χ row N flow.Φ s n i j Z C0 =
        sourceRow α χ row N i j Z +
          (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k) := rfl
    have hbare_eq : trpredBare α f χ row N flow.Φ s n i j Z C0 =
        sourceBare α i j Z +
          (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := rfl
    rw [hsoft_eq, hbare_eq]
    have hsum_soft_nn : 0 ≤ ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hJnn k hk) (hVs_nn k hk)
    have hsum_bare_nn : 0 ≤ ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hJnn k hk) (hVb_nn k hk)
    linarith
  have hSrc_eq := m7sc_predictionSource_eq_sourceRow_add_sourceBare
    α χ row N i j Z
  have hSrc_le : predictionSource α χ row N i j Z ≤
      trpredSoft α f χ row N flow.Φ s n i j Z C0 +
        trpredBare α f χ row N flow.Φ s n i j Z C0 := by
    have hRow_nn : 0 ≤ sourceRow α χ row N i j Z := by
      unfold sourceRow wbpQPair; positivity
    have hBare_nn : 0 ≤ sourceBare α i j Z := by
      unfold sourceBare wbpKPair; positivity
    have hsoft_eq : trpredSoft α f χ row N flow.Φ s n i j Z C0 =
        sourceRow α χ row N i j Z +
          (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k) := rfl
    have hbare_eq : trpredBare α f χ row N flow.Φ s n i j Z C0 =
        sourceBare α i j Z +
          (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := rfl
    have hsum_soft_nn : 0 ≤ ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hJnn k hk) (hVs_nn k hk)
    have hsum_bare_nn : 0 ≤ ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hJnn k hk) (hVb_nn k hk)
    rw [hSrc_eq, hsoft_eq, hbare_eq]
    linarith
  -- sum bound with JK
  have hJKsum : (∑ k ∈ I, RieszChaos.ProofsB.S10Corrected.predictionJK K row N (signB row N) flow.Φ s i k Z *
        m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k) ≤
      M ^ (n + 1) * (K * ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)) := by
    have hterm : ∀ k ∈ I,
        RieszChaos.ProofsB.S10Corrected.predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k ≤
        M ^ (n + 1) * (K * (predictionJ row N (signB row N) flow.Φ s i k Z *
          (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k))) := by
      intro k hk
      have hJK : RieszChaos.ProofsB.S10Corrected.predictionJK K row N (signB row N) flow.Φ s i k Z =
          K * predictionJ row N (signB row N) flow.Φ s i k Z := rfl
      rw [hJK]
      have hVk := hV k hk
      have hJ0 := hJnn k hk
      have hB0 := add_nonneg (hVs_nn k hk) (hVb_nn k hk)
      calc (K * predictionJ row N (signB row N) flow.Φ s i k Z) *
            m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k
          ≤ (K * predictionJ row N (signB row N) flow.Φ s i k Z) *
              (M ^ (n + 1) * (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
                predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)) :=
            mul_le_mul_of_nonneg_left hVk (mul_nonneg hK hJ0)
        _ = M ^ (n + 1) * (K * (predictionJ row N (signB row N) flow.Φ s i k Z *
              (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
                predictionVerrBare α χ row N flow.Φ s n i j Z C0 k))) := by ring
    calc (∑ k ∈ I, RieszChaos.ProofsB.S10Corrected.predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k)
        ≤ ∑ k ∈ I, M ^ (n + 1) * (K * (predictionJ row N (signB row N) flow.Φ s i k Z *
            (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
              predictionVerrBare α χ row N flow.Φ s n i j Z C0 k))) :=
          Finset.sum_le_sum hterm
      _ = M ^ (n + 1) * (K * ∑ k ∈ I,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
                predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.mul_sum]
  have hMpow0 : 0 ≤ M ^ (n + 1) := pow_nonneg hM0 _
  have hcoef : 0 ≤ K * M ^ (n + 1) := mul_nonneg hK hMpow0
  have hRHS_nn : 0 ≤ trpredSoft α f χ row N flow.Φ s n i j Z C0 +
      trpredBare α f χ row N flow.Φ s n i j Z C0 := by
    have hRow_nn : 0 ≤ sourceRow α χ row N i j Z := by
      unfold sourceRow wbpQPair; positivity
    have hBare_nn : 0 ≤ sourceBare α i j Z := by
      unfold sourceBare wbpKPair; positivity
    have hsoft_eq : trpredSoft α f χ row N flow.Φ s n i j Z C0 =
        sourceRow α χ row N i j Z +
          (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k) := rfl
    have hbare_eq : trpredBare α f χ row N flow.Φ s n i j Z C0 =
        sourceBare α i j Z +
          (∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := rfl
    rw [hsoft_eq, hbare_eq]
    have hsum_soft_nn : 0 ≤ ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hJnn k hk) (hVs_nn k hk)
    have hsum_bare_nn : 0 ≤ ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hJnn k hk) (hVb_nn k hk)
    linarith
  have hunfold : m7TrpredRHSJK c K α T f χ row flow n s N i j Z C0 =
      c * predictionSource α χ row N i j Z +
        ∑ k ∈ I, RieszChaos.ProofsB.S10Corrected.predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k := rfl
  rw [hunfold]
  have hsum_le' : (∑ k ∈ I, RieszChaos.ProofsB.S10Corrected.predictionJK K row N (signB row N) flow.Φ s i k Z *
        m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k) ≤
      K * M ^ (n + 1) * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
        trpredBare α f χ row N flow.Φ s n i j Z C0) := by
    calc _ ≤ M ^ (n + 1) * (K * ∑ k ∈ I,
          predictionJ row N (signB row N) flow.Φ s i k Z *
            (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
              predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)) := hJKsum
      _ = (K * M ^ (n + 1)) * (∑ k ∈ I,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
                predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)) := by ring
      _ ≤ (K * M ^ (n + 1)) *
            (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
              trpredBare α f χ row N flow.Φ s n i j Z C0) :=
          mul_le_mul_of_nonneg_left hSum_le hcoef
  calc c * predictionSource α χ row N i j Z +
        ∑ k ∈ I, RieszChaos.ProofsB.S10Corrected.predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k
      ≤ c * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
            trpredBare α f χ row N flow.Φ s n i j Z C0) +
          K * M ^ (n + 1) * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
            trpredBare α f χ row N flow.Φ s n i j Z C0) := by
        linarith [mul_le_mul_of_nonneg_left hSrc_le hc, hsum_le']
    _ = (c + K * (max 1 (max c K)) ^ (n + 1)) *
          (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
            trpredBare α f χ row N flow.Φ s n i j Z C0) := by
        dsimp [M]; ring

end RieszChaos.ProofsB.S11
