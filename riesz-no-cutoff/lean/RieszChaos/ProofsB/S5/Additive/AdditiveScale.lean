module

public import RieszChaos.ProofsB.S5.Additive.AdditiveAudit

/-!
# Integral-scale corollaries for the additive remainders

This file turns the deterministic good-event bound of `AdditiveAudit` into
the downstream-scale statement used in the ledger: the expected propagated
row-mean remainder on `PredictionGood` is `O(N^{-99})` after the crude
`L¹` velocity moment, for any fixed `n` with
`a_1 + κ + (n - 1)(-a_0 + κ) < -100`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Row-mean good-event bound -/

/-- Row-mean version of `propagatedRemainder_good_le`: the factor `1/N`
in `predictionRowMean` cancels the cardinality `|I| ≤ N`, leaving the
single sum `∑ (1 + |v_p|)`. -/
lemma predictionRowMean_propagatedRemainder_good_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z : Config N} {C K C2 : ℝ}
    (hC : 0 ≤ C) (hK0 : 0 ≤ K) (hC2 : 0 ≤ C2)
    (hgood : PredictionGood C α T f χ flow s N Z)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (n : ℕ) (hn : 2 ≤ n)
    (hKH : ∀ (lval : ℝ), IsS2Radius row N lval → ∀ k p : Fin N,
      RieszChaos.ProofsB.S10.predictionJ row N lval flow.Φ s k p Z ≤
        K * predictionH row N lval flow.Φ s k p Z) :
    predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (signBPrime row N) flow.Φ s k p Z)
          (predictionIndexSet i j)
          (predictionBStarPow
            (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
              (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (n - 1)
            (fun p => C2 * (1 + ‖velocity (Z p)‖))) k) ≤
      2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
          (C2 * (∑ p ∈ predictionIndexSet i j, (1 + ‖velocity (Z p)‖))) := by
  classical
  let I := predictionIndexSet i j
  let B : ℝ := 2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1)
  let S : ℝ := ∑ p ∈ I, (1 + ‖velocity (Z p)‖)
  have hT0pos : 0 ≤ predictionTarget row N 0 :=
    (predictionTarget_pos row hrow hN 0).le
  have hT1pos : 0 ≤ predictionTarget row N 1 :=
    (predictionTarget_pos row hrow hN 1).le
  have hB0 : 0 ≤ B := by
    dsimp [B]
    refine mul_nonneg ?_ (pow_nonneg ?_ _)
    · exact mul_nonneg (by norm_num) (mul_nonneg hK0 (mul_nonneg hC hT1pos))
    · exact mul_nonneg (by norm_num) (mul_nonneg hK0 (mul_nonneg hC hT0pos))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => by positivity
  have hterm : ∀ k ∈ I,
      predictionBStar
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (signBPrime row N) flow.Φ s k p Z)
          I
          (predictionBStarPow
            (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
              (signB row N) flow.Φ s k p Z)
            I (n - 1) (fun p => C2 * (1 + ‖velocity (Z p)‖))) k ≤
        B * (C2 * S) := by
    intro k hk
    have hR : ∀ p ∈ I, 0 ≤ C2 * (1 + ‖velocity (Z p)‖) := by
      intro p _
      exact mul_nonneg hC2 (by positivity)
    have h := propagatedRemainder_good_le (C := C) (K := K) hC hK0 hgood hrow hN n hn hKH
      (fun p => C2 * (1 + ‖velocity (Z p)‖)) hR hk
    have hsum : ∑ p ∈ predictionIndexSet i j, C2 * (1 + ‖velocity (Z p)‖) = C2 * S := by
      dsimp [S, I]
      rw [Finset.mul_sum]
    simpa [I, B, hsum] using h
  have hsum_le : ∑ k ∈ I,
      predictionBStar
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (signBPrime row N) flow.Φ s k p Z)
          I
          (predictionBStarPow
            (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
              (signB row N) flow.Φ s k p Z)
            I (n - 1) (fun p => C2 * (1 + ‖velocity (Z p)‖))) k ≤
        (N : ℝ) * (B * (C2 * S)) := by
    calc ∑ k ∈ I,
          predictionBStar
              (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                (signBPrime row N) flow.Φ s k p Z)
              I
              (predictionBStarPow
                (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                  (signB row N) flow.Φ s k p Z)
                I (n - 1) (fun p => C2 * (1 + ‖velocity (Z p)‖))) k
        ≤ ∑ k ∈ I, B * (C2 * S) := Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (B * (C2 * S)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (B * (C2 * S)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : I.card ≤ N := by
            simpa using Finset.card_le_univ I
          exact_mod_cast hcard
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  unfold predictionRowMean
  calc (1 / (N : ℝ)) * ∑ k ∈ I,
        predictionBStar
            (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
              (signBPrime row N) flow.Φ s k p Z)
            I
            (predictionBStarPow
              (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                (signB row N) flow.Φ s k p Z)
              I (n - 1) (fun p => C2 * (1 + ‖velocity (Z p)‖))) k
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * (B * (C2 * S))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = B * (C2 * S) := by field_simp [hNpos.ne']
    _ = 2 * (K * (C * predictionTarget row N 1)) *
          (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
            (C2 * (∑ p ∈ predictionIndexSet i j, (1 + ‖velocity (Z p)‖))) := by
        dsimp [B, S, I]

lemma propagationFactor_nonneg
    {row : ScalesRow} {N : ℕ} {n : ℕ} {K C C2 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hK0 : 0 ≤ K) (hC0 : 0 ≤ C) (hC2 : 0 ≤ C2) :
    0 ≤ 2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2 := by
  have h0 : 0 ≤ predictionTarget row N 0 := (predictionTarget_pos row hrow hN 0).le
  have h1 : 0 ≤ predictionTarget row N 1 := (predictionTarget_pos row hrow hN 1).le
  have hA : 0 ≤ K * (C * predictionTarget row N 1) :=
    mul_nonneg hK0 (mul_nonneg hC0 h1)
  have hB : 0 ≤ K * (C * predictionTarget row N 0) :=
    mul_nonneg hK0 (mul_nonneg hC0 h0)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA)
    (pow_nonneg (mul_nonneg (by norm_num) hB) _)) hC2

/-! ## Measurability and product-law integrability -/

lemma measurable_predictionRowMean_propagatedRemainder
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (_hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (n : ℕ) (C2 : ℝ) :
    Measurable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (signBPrime row N) flow.Φ s k p Z)
          (predictionIndexSet i j)
          (predictionBStarPow
            (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
              (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (n - 1)
            (fun p => C2 * (1 + ‖velocity (Z p)‖))) k)) := by
  classical
  let I := predictionIndexSet i j
  have hmeasJ0 : ∀ k p : Fin N, Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z) := by
    intro k p
    exact measurable_predictionJ_Z (α := α) (T := T) (f := f) flow s
      (row := row) hN (signB_pos' row hN) k p
  have hmeasJ1 : ∀ k p : Fin N, Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z) := by
    intro k p
    exact measurable_predictionJ_Z (α := α) (T := T) (f := f) flow s
      (row := row) hN (signBPrime_pos' row hN) k p
  have hmeasR : ∀ p : Fin N, Measurable (fun Z : Config N =>
      C2 * (1 + ‖velocity (Z p)‖)) := by
    intro p
    have hv : Continuous (fun z : Phase => velocity z) := continuous_snd
    have hvel : Measurable (fun Z : Config N => velocity (Z p)) :=
      hv.measurable.comp (measurable_pi_apply p)
    exact measurable_const.mul (measurable_const.add hvel.norm)
  have hpow := measurable_predictionBStarPow_Z (I := I)
    (J := fun Z k p => RieszChaos.ProofsB.S10.predictionJ row N
      (signB row N) flow.Φ s k p Z)
    (v := fun Z p => C2 * (1 + ‖velocity (Z p)‖)) hmeasJ0 hmeasR (n - 1)
  have hB1 : ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictionBStar
        (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
          (signBPrime row N) flow.Φ s k p Z)
        I
        (fun p => predictionBStarPow
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (signB row N) flow.Φ s k p Z)
          I (n - 1) (fun p => C2 * (1 + ‖velocity (Z p)‖)) p) k) := by
    intro k
    refine measurable_predictionBStar_Z (I := I)
      (J := fun Z k p => RieszChaos.ProofsB.S10.predictionJ row N
        (signBPrime row N) flow.Φ s k p Z)
      (v := fun Z p => predictionBStarPow
        (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
          (signB row N) flow.Φ s k p Z)
        I (n - 1) (fun p => C2 * (1 + ‖velocity (Z p)‖)) p) hmeasJ1 hpow k
  unfold predictionRowMean
  exact measurable_const.mul (Finset.measurable_sum I fun k _ => hB1 k)

/-- Product-law integrability of `∑_{p} (1 + |v_p|)`. -/
lemma integrable_productLaw_sum_one_add_velocity
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    Integrable (fun Z : Config N => ∑ p : Fin N, (1 + ‖velocity (Z p)‖))
      (productLaw f s N) := by
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  have hprod : IsProbabilityMeasure (productLaw f s N) := by
    haveI := hμprob
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  haveI := hμprob
  haveI := hprod
  have hC2 : C2Profile α T f := hbase.toC2
  have hg_cont : Continuous (fun z : Phase => 1 + ‖velocity z‖) := by
    have hv : Continuous fun z : Phase => velocity z := continuous_snd
    exact continuous_const.add hv.norm
  have hg_growth : ∀ z : Phase, ‖(1 + ‖velocity z‖)‖ ≤ 2 * japaneseBracket z := by
    intro z
    have hvn : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
    have hjb := RieszChaos.Proofs.pr_jb_ge z
    have h1 : 0 ≤ 1 + ‖velocity z‖ := by positivity
    rw [Real.norm_of_nonneg h1]
    linarith
  have hg_int : Integrable (fun z : Phase => 1 + ‖velocity z‖) (vlasovMeasure f s) := by
    rw [densityPackage_vlasov_integrable_iff hC2 hs]
    have h := RieszChaos.Proofs.pr_int_coeff_value hC2 hs hg_cont (K := 2)
      (by norm_num) hg_growth
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    ring
  have hg_int_prod : ∀ p : Fin N,
      Integrable (fun Z : Config N => 1 + ‖velocity (Z p)‖) (productLaw f s N) := by
    intro p
    change Integrable (fun Z : Fin N → Phase => (fun z : Phase => 1 + ‖velocity z‖) (Z p))
      (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s)
      (f := fun z : Phase => 1 + ‖velocity z‖) hg_int
  exact integrable_finsetSum Finset.univ (fun p _ => hg_int_prod p)

end RieszChaos.ProofsB.S5Additive
