module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.TwoLawAuxA
public import RieszChaos.ProofsB.S10.S10RowWbpMain
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S2S2StatementsProved
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S10.S10RowWbpMain`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

theorem S10RowInputs_wbp_mean_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    {η : ℝ} (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (s : ℝ),
      s ∈ profileTimeInterval T → ∀ (i j : Fin N),
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z)
          ∂(productLaw (lawN N) s N)) ≤
      C * (N : ℝ) ^ η *
        ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  obtain ⟨CQ, hCQ0, hQev⟩ := s2_conditional_Q_close_proved_gen hbase hχ hrow hα hd2
  obtain ⟨CK, hCK0, hKunif⟩ := exists_uniform_wbpKPair_pair_integral_le_gen hbase hα hα2
  refine ⟨max CQ CK, le_trans hCQ0 (le_max_left CQ CK), ?_⟩
  filter_upwards [hQev, eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (2 : ℕ)] with N hQN hN1 hN2
  intro s hs i j
  let I := predictionIndexSet i j
  let lval := signBPrime row N
  let μ := vlasovMeasure (lawN N) s
  let ν := Measure.pi fun _ : Fin N => μ
  have hN : 1 ≤ N := hN1
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hl : 0 < lval := signBPrime_pos' row hN
  have hle_b := signBPrime_le_signB_le_signH row hrow hN
  have hlh : lval ≤ signH row N := hle_b.1.trans hle_b.2
  have hQint := wbpQPair_pair_integrable_gen hbase hχ hrow hα hα2 hN hl hlh hs
  have hKint := wbpKPair_pair_integrable_gen hbase hα hα2 (N := N) hs
  have hclose : ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ ∂μ ≤
        CQ * lval ^ (1 + (row.d : ℝ)) := by
    intro ξ
    have hlt : lval < signH row N := (s2_radius_lt_h hrow hN2).2
    exact ((hbase.integral_lawN_le N hs (fun z => norm_nonneg _)
      (gaA_Q_diff_integrable_lawD hbase hχ hrow hα hN1 hl hlt hs ξ)).2).trans
      (hQN lval (Or.inr rfl) s hs ξ)
  let BQ : ℝ := CQ * lval ^ (1 + (row.d : ℝ))
  have hBQ0 : 0 ≤ BQ := mul_nonneg hCQ0 (Real.rpow_nonneg hl.le _)
  have hterm_int_ν : ∀ k ∈ I,
      Integrable (fun Z : Config N =>
        predictionWNoJ α χ row N (signBPrime row N) i j k Z) ν := by
    intro k hk
    have h := integrable_wbp_noJ_gen hbase hχ hrow hα hα2 hN i j hs hk
    rwa [productLaw_eq_pi_gen (lawN := lawN)] at h
  have hPairQ_int : ∀ {a b : Fin N}, a ≠ b →
      Integrable (fun Z : Config N =>
        wbpQPair α χ row N lval (Z a) (Z b)) ν := by
    intro a b hab
    exact integrable_pair_eval_of_integrable
      (measurable_wbpQPair_uncurry α hχ row N lval) hQint hab
  have hPairK_int : ∀ {a b : Fin N}, a ≠ b →
      Integrable (fun Z : Config N =>
        wbpKPair α (Z a) (Z b)) ν := by
    intro a b hab
    exact integrable_pair_eval_of_integrable
      (measurable_wbpKPair_uncurry α) hKint hab
  have hPairQ_le : ∀ {a b : Fin N}, a ≠ b →
      (∫ Z : Config N, wbpQPair α χ row N lval (Z a) (Z b) ∂ν) ≤ BQ := by
    intro a b hab
    have hEq := integral_pair_eval_of_integrable
      (measurable_wbpQPair_uncurry α hχ row N lval) hQint hab
    rw [hEq]
    exact wbpQPair_pair_integral_le_gen hbase hχ hrow hα hα2 hN hl hlh hs hclose
  have hPairK_le : ∀ {a b : Fin N}, a ≠ b →
      (∫ Z : Config N, wbpKPair α (Z a) (Z b) ∂ν) ≤ CK := by
    intro a b hab
    have hEq := integral_pair_eval_of_integrable
      (measurable_wbpKPair_uncurry α) hKint hab
    rw [hEq]
    exact hKunif s hs N
  have hWint : ∀ k ∈ I,
      (∫ Z : Config N, predictionWNoJ α χ row N lval i j k Z ∂ν) =
        (1 / (N : ℝ)) *
          ((∑ p ∈ I.erase k, ∫ Z : Config N,
              wbpQPair α χ row N lval (Z k) (Z p) ∂ν) +
            ∫ Z : Config N, wbpKPair α (Z k) (Z i) ∂ν) := by
    intro k hk
    have hcomp := integrable_wbp_components_gen hbase hχ hrow hα hα2 hN i j hs hk
    have hQsum_int : Integrable (fun Z : Config N =>
        ∑ p ∈ I.erase k, wbpQPair α χ row N lval (Z k) (Z p)) ν := hcomp.1
    have hKcomp_int : Integrable (fun Z : Config N =>
        wbpKPair α (Z k) (Z i)) ν := hcomp.2
    have hfun : (fun Z : Config N => predictionWNoJ α χ row N lval i j k Z) =
        fun Z => (1 / (N : ℝ)) *
          ((∑ p ∈ I.erase k, wbpQPair α χ row N lval (Z k) (Z p)) +
            wbpKPair α (Z k) (Z i)) := by
      funext Z
      simp only [predictionWNoJ, wbpQPair, wbpKPair, I]
    rw [hfun, integral_const_mul]
    congr 1
    rw [integral_add hQsum_int hKcomp_int]
    congr 1
    rw [integral_finsetSum (I.erase k)]
    intro p hp
    have hpk : p ≠ k := (Finset.mem_erase.mp hp).1
    exact hPairQ_int (a := k) (b := p) (Ne.symm hpk)
  have hW_le : ∀ k ∈ I,
      (∫ Z : Config N, predictionWNoJ α χ row N lval i j k Z ∂ν) ≤
        (1 / (N : ℝ)) * ((N : ℝ) * BQ + CK) := by
    intro k hk
    rw [hWint k hk]
    have hcard : ((I.erase k).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast card_erase_le (i := i) (j := j) (k := k) hk
    have hQsum_le : (∑ p ∈ I.erase k, ∫ Z : Config N,
          wbpQPair α χ row N lval (Z k) (Z p) ∂ν) ≤ (N : ℝ) * BQ := by
      calc ∑ p ∈ I.erase k, (∫ Z : Config N,
              wbpQPair α χ row N lval (Z k) (Z p) ∂ν)
          ≤ ∑ _p ∈ I.erase k, BQ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpk : p ≠ k := (Finset.mem_erase.mp hp).1
            exact hPairQ_le (a := k) (b := p) (Ne.symm hpk)
        _ = ((I.erase k).card : ℝ) * BQ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * BQ := mul_le_mul_of_nonneg_right hcard hBQ0
    have hK_le : (∫ Z : Config N, wbpKPair α (Z k) (Z i) ∂ν) ≤ CK := by
      have hk_i : k ≠ i := ((mem_predictionIndexSet).1 hk).1
      exact hPairK_le (a := k) (b := i) hk_i
    exact mul_le_mul_of_nonneg_left (add_le_add hQsum_le hK_le) (by positivity)
  have hrow_int_eq : (∫ Z : Config N, predictionRowMean I
        (fun k => predictionWNoJ α χ row N lval i j k Z) ∂ν)
      = (1 / (N : ℝ)) * ∑ k ∈ I,
          ∫ Z : Config N, predictionWNoJ α χ row N lval i j k Z ∂ν := by
    change (∫ Z : Config N, (1 / (N : ℝ)) * ∑ k ∈ I,
        predictionWNoJ α χ row N lval i j k Z ∂ν) = _
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum I (fun k hk => hterm_int_ν k hk)]
  have hIcard : (I.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast card_indexSet_le (N := N) i j
  have hNn : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
  have hStep1 : (∫ Z : Config N, predictionRowMean I
        (fun k => predictionWNoJ α χ row N lval i j k Z) ∂ν) ≤
      BQ + CK * (N : ℝ)⁻¹ := by
    rw [hrow_int_eq]
    calc (1 / (N : ℝ)) * ∑ k ∈ I,
          ∫ Z : Config N, predictionWNoJ α χ row N lval i j k Z ∂ν
        ≤ (1 / (N : ℝ)) * ∑ k ∈ I,
            ((1 / (N : ℝ)) * ((N : ℝ) * BQ + CK)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hW_le k hk) ?_
          positivity
      _ = (1 / (N : ℝ)) * ((I.card : ℝ) *
            ((1 / (N : ℝ)) * ((N : ℝ) * BQ + CK))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (N : ℝ)) * ((N : ℝ) *
            ((1 / (N : ℝ)) * ((N : ℝ) * BQ + CK))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right hIcard ?_
          positivity
      _ = BQ + CK * (N : ℝ)⁻¹ := by
          field_simp
  have hBQ_le : BQ ≤ (max CQ CK) * lval ^ (1 + (row.d : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left CQ CK) (Real.rpow_nonneg hl.le _)
  have hCK_le : CK * (N : ℝ)⁻¹ ≤ (max CQ CK) * (N : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (le_max_right CQ CK) (by positivity)
  have hmain_le : BQ + CK * (N : ℝ)⁻¹ ≤
      (max CQ CK) * (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    calc BQ + CK * (N : ℝ)⁻¹
        ≤ (max CQ CK) * lval ^ (1 + (row.d : ℝ)) +
            (max CQ CK) * (N : ℝ)⁻¹ := add_le_add hBQ_le hCK_le
      _ = (max CQ CK) * (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by ring
  have hbr0 : 0 ≤ lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
    exact add_nonneg (Real.rpow_nonneg hl.le _) (by positivity)
  have hNη1 : (1 : ℝ) ≤ (N : ℝ) ^ η :=
    Real.one_le_rpow (by exact_mod_cast hN1) hη
  have hM0 : 0 ≤ max CQ CK := le_trans hCQ0 (le_max_left CQ CK)
  have hfinal : (max CQ CK) * (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) ≤
      (max CQ CK) * (N : ℝ) ^ η *
        (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    calc (max CQ CK) * (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
        ≤ (max CQ CK) * ((N : ℝ) ^ η *
            (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          simpa using mul_le_mul_of_nonneg_right hNη1 hbr0
      _ = (max CQ CK) * (N : ℝ) ^ η *
            (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by ring
  calc (∫ Z : Config N, predictionRowMean I
        (fun k => predictionWNoJ α χ row N lval i j k Z) ∂ν)
      ≤ BQ + CK * (N : ℝ)⁻¹ := hStep1
    _ ≤ (max CQ CK) * (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := hmain_le
    _ ≤ (max CQ CK) * (N : ℝ) ^ η *
          (lval ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := hfinal
    _ = (max CQ CK) * (N : ℝ) ^ η *
          ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := rfl

end RieszChaos.ProofsB.S10
