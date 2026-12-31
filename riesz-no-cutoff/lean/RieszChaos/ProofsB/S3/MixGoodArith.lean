module

public import RieszChaos.ProofsB.S3.MixGoodBasic
public import RieszChaos.ProofsB.S3.GoodMainArithmetic

/-!
# Arithmetic conditions for the mixture-law bias bound
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mix_gap_bias3 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (1 / 10 : ℝ) ≤
        2 + (row.h : ℝ) - 3 * radiusExp row j := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, predictionA0, predictionA1, predictionKappa,
      radiusExp, scalesRowSubcritical, scalesRowCoulomb]

lemma eventual_mix_bias1 (Cclose : ℝ) (hC : 0 ≤ Cclose) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (Cclose * (signH row N * (predictionRadii row N j) ^ (1 + (row.d : ℝ)))) ≤
        predictionTarget row N j / 96 := by
  filter_upwards [eventual_uniform_scale_bound (C := Cclose) (c := 96) (ε := 1 / 10)
      hC (by norm_num) (by norm_num)
      (p := fun row j => 2 * (row.h : ℝ) + (row.d : ℝ) * radiusExp row j)
      (q := fun row j => targetExp row j) gap_cond6,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := bias_term1_eq row N j hN1
  have hEq : (signH row N / predictionRadii row N j) *
        (Cclose * (signH row N * (predictionRadii row N j) ^ (1 + (row.d : ℝ)))) =
      Cclose * ((signH row N) ^ 2 * (predictionRadii row N j) ^ (row.d : ℝ)) := by
    have hL : predictionRadii row N j ≠ 0 :=
      (predictionRadii_pos row hN1 j).ne'
    have hpow : (predictionRadii row N j) ^ (1 + (row.d : ℝ)) =
        predictionRadii row N j * (predictionRadii row N j) ^ (row.d : ℝ) := by
      rw [Real.rpow_add (predictionRadii_pos row hN1 j), Real.rpow_one]
    rw [hpow]
    have hNne : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      positivity
    field_simp [hL, hNne]
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  exact hN row hrow j

lemma eventual_mix_bias2 (Ccap : ℝ) (hC : 0 ≤ Ccap) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (3 * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) ≤
        predictionTarget row N j / 96 := by
  filter_upwards [eventual_uniform_scale_bound (C := 3 * Ccap) (c := 96)
      (ε := predictionKappa / 2) (by positivity) (by norm_num)
      (by linarith [predictionKappa_pos])
      (p := fun row j => targetExp row j + predictionKappa)
      (q := fun row j => targetExp row j) gap_cond7,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := bias_term2_eq row N j hN1
  have hEq : (signH row N / predictionRadii row N j) *
        (3 * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) =
      (3 * Ccap) * ((signH row N / predictionRadii row N j) *
        ((predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) := by ring
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  exact hN row hrow j

lemma eventual_mix_bias3 (CQ : ℝ) (hCQ : 0 ≤ CQ) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (2 * mixEta N * (CQ * (predictionRadii row N j) ^ (-2 : ℝ))) ≤
        predictionTarget row N j / 96 := by
  filter_upwards [eventual_uniform_scale_bound (C := 2 * CQ) (c := 96)
      (ε := 1 / 10) (by positivity) (by norm_num) (by norm_num)
      (p := fun row j => 2 + (row.h : ℝ) - 3 * radiusExp row j)
      (q := fun row j => targetExp row j) mix_gap_bias3,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  let r : ℝ := radiusExp row j
  let l : ℝ := predictionRadii row N j
  have hlpos : 0 < l := predictionRadii_pos row hN1 j
  have hrad : l = lengthScale r N := by
    simpa [l, r] using predictionRadii_eq_lengthScale_target row N j
  have hH : signH row N = lengthScale (row.h : ℝ) N := rfl
  have heta : mixEta N ≤ lengthScale (2 : ℝ) N := by
    simpa [mixEta, lengthScale] using mixEta_le_inv_sq N
  have hl3 : l ^ (-3 : ℝ) = lengthScale (-3 * r) N := by
    rw [hrad]
    unfold lengthScale
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    congr 1
    ring
  have hrew : (signH row N / l) * (2 * mixEta N * (CQ * l ^ (-2 : ℝ))) =
      2 * CQ * (mixEta N * signH row N * l ^ (-3 : ℝ)) := by
    have hl1 : l ^ (-1 : ℝ) = l⁻¹ := Real.rpow_neg_one l
    have hadd : l ^ (-3 : ℝ) = l ^ (-2 : ℝ) * l ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hlpos]
      norm_num
    rw [hadd, hl1]
    field_simp [hlpos.ne']
  have hηH : mixEta N * signH row N * l ^ (-3 : ℝ) ≤
      lengthScale (2 + (row.h : ℝ) - 3 * r) N := by
    rw [hH, hl3]
    have hpos1 : 0 ≤ lengthScale (row.h : ℝ) N := lengthScale_nonneg _ hN1
    have hpos2 : 0 ≤ lengthScale (-3 * r) N := lengthScale_nonneg _ hN1
    calc mixEta N * lengthScale (row.h : ℝ) N * lengthScale (-3 * r) N
        ≤ lengthScale (2 : ℝ) N * lengthScale (row.h : ℝ) N *
            lengthScale (-3 * r) N := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right heta hpos1) hpos2
      _ = lengthScale (2 : ℝ) N *
            (lengthScale (row.h : ℝ) N * lengthScale (-3 * r) N) := by ring
      _ = lengthScale (2 : ℝ) N * lengthScale ((row.h : ℝ) + (-3 * r)) N := by
          rw [← lengthScale_mul (row.h : ℝ) (-3 * r) (N := N) hN1]
      _ = lengthScale (2 + ((row.h : ℝ) + (-3 * r))) N := by
          rw [← lengthScale_mul (2 : ℝ) ((row.h : ℝ) + (-3 * r)) (N := N) hN1]
      _ = lengthScale (2 + (row.h : ℝ) + (-3 * r)) N := by congr 1; ring
      _ = lengthScale (2 + (row.h : ℝ) - 3 * r) N := by congr 1; ring
  have htarget : predictionTarget row N j = lengthScale (targetExp row j) N :=
    predictionTarget_eq_lengthScale_target row N j
  calc (signH row N / predictionRadii row N j) *
        (2 * mixEta N * (CQ * (predictionRadii row N j) ^ (-2 : ℝ)))
      = 2 * CQ * (mixEta N * signH row N * l ^ (-3 : ℝ)) := by
        simpa [l] using hrew
    _ ≤ 2 * CQ * lengthScale (2 + (row.h : ℝ) - 3 * r) N := by
        exact mul_le_mul_of_nonneg_left hηH (by positivity)
    _ ≤ lengthScale (targetExp row j) N / 96 := by
        simpa [r] using hN row hrow j
    _ = predictionTarget row N j / 96 := by rw [htarget]

end RieszChaos.ProofsB
