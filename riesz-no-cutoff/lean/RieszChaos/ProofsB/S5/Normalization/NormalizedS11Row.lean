module

public import RieszChaos.ProofsB.S5.Normalization.NormalizedS11Bridge

/-!
# The S10 row estimate with the corrected `NoJ` propagated error

`S10.eq_row_of_rowInputs` bounds the mean row of `predictionVerrNoJ` by
`(n + C0) * C * ...`.  With the corrected `NoJ` error `predictionVerrNoJC 2`
(whose two source terms carry the factor `2`), the same proof gives the same
bound with the single constant doubled: `2 * (n + C0) * C * ...`.  This is
the only change in the `eq:row` target estimate: a multiplicative constant,
no power of `N` and no exponent condition.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive
open RieszChaos.ProofsB.S11

lemma predictionVerrNoJC_eq_sum (c : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) :
    predictionVerrNoJC c α f χ row N Φ s n i j Z C0 =
      fun k =>
        c * (predictionWNoJ α χ row N (signBPrime row N) i j k Z
        + (∑ r ∈ Finset.range (n - 1),
            predictionBStar (predictionJMatrix row N (signBPrime row N) Φ s Z)
              (predictionIndexSet i j)
              (predictionBStarPow (predictionJMatrix row N (signB row N) Φ s Z)
                (predictionIndexSet i j) r
                (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k))
        + C0 * predictionBStar (predictionJMatrix row N (signBPrime row N) Φ s Z)
              (predictionIndexSet i j)
              (predictionBStarPow (predictionJMatrix row N (signB row N) Φ s Z)
                (predictionIndexSet i j) (n - 1)
                (fun p => ‖predictionDelta α f s N Z p‖)) k := by
  funext k
  unfold predictionVerrNoJC
  rw [predictionBStar_sum]

/-- `eq_row_of_rowInputs` with the corrected `NoJ` error: the constant
`(n + C0) * C` is doubled. -/
theorem eq_row_of_rowInputs_two
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {C0 η C : ℝ}
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hn : 1 ≤ n)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hIn : S10RowInputs α T f χ row flow n s N i j C0 η C) :
    (signH row N) ^ 2 *
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k)
        ∂(productLaw f s N)) ≤
    2 * ((n + C0) * C * (N : ℝ) ^ η *
      ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
        (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹)) := by
  classical
  let I := predictionIndexSet i j
  let μ := productLaw f s N
  let J0 : Config N → Fin N → Fin N → ℝ := fun Z =>
    predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ := fun Z =>
    predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z k =>
    predictionWNoJ α χ row N (signB row N) i j k Z
  let Wbp : Config N → Fin N → ℝ := fun Z k =>
    predictionWNoJ α χ row N (signBPrime row N) i j k Z
  let WbpMean : Config N → ℝ := fun Z => predictionRowMean I (Wbp Z)
  let P : ℕ → Config N → ℝ := fun r Z => predictionRowMean I
    (fun k => predictionBStar (J1 Z) I (predictionBStarPow (J0 Z) I r (Wb Z)) k)
  let Tail : Config N → ℝ := fun Z => predictionRowMean I
    (fun k => predictionBStar (J1 Z) I
      (predictionBStarPow (J0 Z) I (n - 1)
        (fun p => ‖predictionDelta α f s N Z p‖)) k)
  have hmean_eq : ∀ Z : Config N,
      predictionRowMean I (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k) =
        2 * (WbpMean Z + (∑ r ∈ Finset.range (n - 1), P r Z)) + C0 * Tail Z := by
    intro Z
    have h := predictionVerrNoJC_eq_sum 2 α f χ row N flow.Φ s n i j Z C0
    have h2 : predictionRowMean I
          (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k) =
        predictionRowMean I (fun k =>
          2 * (Wbp Z k + (∑ r ∈ Finset.range (n - 1),
              predictionBStar (J1 Z) I (predictionBStarPow (J0 Z) I r (Wb Z)) k))
          + C0 * predictionBStar (J1 Z) I
              (predictionBStarPow (J0 Z) I (n - 1)
                (fun p => ‖predictionDelta α f s N Z p‖)) k) := by
      have hfuneq : (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k) =
          fun k => 2 * (Wbp Z k + (∑ r ∈ Finset.range (n - 1),
              predictionBStar (J1 Z) I (predictionBStarPow (J0 Z) I r (Wb Z)) k))
            + C0 * predictionBStar (J1 Z) I
                (predictionBStarPow (J0 Z) I (n - 1)
                  (fun p => ‖predictionDelta α f s N Z p‖)) k := by
        funext k
        exact congrFun h k
      rw [hfuneq]
    rw [h2]
    simp only [predictionRowMean_add, predictionRowMean_const_mul]
    rw [predictionRowMean_finset_sum]
  have hintP : ∀ r ∈ Finset.range (n - 1), Integrable (P r) μ := by
    intro r hr
    simpa [P, μ, J0, J1, Wb, I] using hIn.int_pow r hr
  have hintSum : Integrable (fun Z => ∑ r ∈ Finset.range (n - 1), P r Z) μ :=
    integrable_finset_sum' (Finset.range (n - 1)) hintP
  have hintWbp : Integrable WbpMean μ := by
    simpa [WbpMean, μ, I, Wbp] using hIn.int_wbp
  have hintTail : Integrable Tail μ := by
    simpa [Tail, μ, J0, J1, I] using hIn.int_tail
  have hintCorr : Integrable (fun Z : Config N =>
      predictionRowMean I (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k)) μ := by
    have hEqFun : (fun Z : Config N =>
        predictionRowMean I (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k)) =
        fun Z => 2 * (WbpMean Z + (∑ r ∈ Finset.range (n - 1), P r Z)) + C0 * Tail Z := by
      funext Z
      exact hmean_eq Z
    rw [hEqFun]
    exact (((hintWbp.add hintSum).const_mul 2).add (hintTail.const_mul C0))
  -- pointwise domination of the corrected row mean by twice the old one
  have hpoint : ∀ Z : Config N,
      predictionRowMean I (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k) ≤
        2 * predictionRowMean I (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) := by
    intro Z
    unfold predictionRowMean
    have hsum : ∑ k ∈ I, predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k ≤
        ∑ k ∈ I, 2 * predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact predictionVerrNoJC_two_le_two_mul hrow hN hC0 k hk
    have hsum2 : ∑ k ∈ I, 2 * predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k =
        2 * ∑ k ∈ I, predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k := by
      rw [Finset.mul_sum]
    have hfac : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    calc (1 / (N : ℝ)) * ∑ k ∈ I,
          predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k
        ≤ (1 / (N : ℝ)) * ∑ k ∈ I,
            2 * predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k :=
          mul_le_mul_of_nonneg_left hsum hfac
      _ = (1 / (N : ℝ)) * (2 * ∑ k ∈ I,
            predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) := by rw [hsum2]
      _ = 2 * ((1 / (N : ℝ)) * ∑ k ∈ I,
            predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) := by ring
  have hintOld : Integrable (fun Z : Config N =>
      predictionRowMean I (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)) μ := by
    have hEqFun : (fun Z : Config N =>
        predictionRowMean I (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)) =
        fun Z => WbpMean Z + (∑ r ∈ Finset.range (n - 1), P r Z) + C0 * Tail Z := by
      funext Z
      have h := predictionVerrNoJ_eq_sum α f χ row N flow.Φ s n i j Z C0
      have h2 : predictionRowMean I
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) =
          predictionRowMean I (fun k =>
            Wbp Z k + (∑ r ∈ Finset.range (n - 1),
              predictionBStar (J1 Z) I (predictionBStarPow (J0 Z) I r (Wb Z)) k)
            + C0 * predictionBStar (J1 Z) I
                (predictionBStarPow (J0 Z) I (n - 1)
                  (fun p => ‖predictionDelta α f s N Z p‖)) k) := by
        have hfuneq : (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) =
            fun k => Wbp Z k + (∑ r ∈ Finset.range (n - 1),
              predictionBStar (J1 Z) I (predictionBStarPow (J0 Z) I r (Wb Z)) k)
              + C0 * predictionBStar (J1 Z) I
                  (predictionBStarPow (J0 Z) I (n - 1)
                    (fun p => ‖predictionDelta α f s N Z p‖)) k := by
          funext k
          exact congrFun h k
        rw [hfuneq]
      rw [h2]
      simp only [predictionRowMean_add, predictionRowMean_const_mul]
      rw [predictionRowMean_finset_sum]
    rw [hEqFun]
    exact (hintWbp.add hintSum).add (hintTail.const_mul C0)
  have hint2old : Integrable (fun Z : Config N =>
      2 * predictionRowMean I (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)) μ :=
    hintOld.const_mul 2
  have hint_int := integral_mono hintCorr hint2old hpoint
  have hsq : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
  have hmono :
      (signH row N) ^ 2 *
        (∫ Z, predictionRowMean I
          (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k) ∂μ) ≤
      (signH row N) ^ 2 *
        (2 * ∫ Z, predictionRowMean I
          (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ) := by
    have h2 : (∫ Z : Config N,
        2 * predictionRowMean I (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ) =
        2 * ∫ Z : Config N,
          predictionRowMean I (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ :=
      integral_const_mul 2 _
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hint_int hsq
  have hold := eq_row_of_rowInputs hC hC0 hn hrow hN hIn
  have hmono2 : (signH row N) ^ 2 *
        (∫ Z, predictionRowMean I
          (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k) ∂μ) ≤
      2 * ((signH row N) ^ 2 *
        (∫ Z, predictionRowMean I
          (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ)) := by
    calc (signH row N) ^ 2 *
          (∫ Z, predictionRowMean I
            (fun k => predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k) ∂μ)
        ≤ (signH row N) ^ 2 *
          (2 * ∫ Z, predictionRowMean I
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ) := hmono
      _ = 2 * ((signH row N) ^ 2 *
          (∫ Z, predictionRowMean I
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ)) := by ring
  exact le_trans hmono2 (mul_le_mul_of_nonneg_left hold (by norm_num))

end RieszChaos.ProofsB.S5AdditiveNorm
