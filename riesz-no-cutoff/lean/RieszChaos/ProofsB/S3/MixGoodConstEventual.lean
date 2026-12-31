module

public import RieszChaos.ProofsB.S3.GoodMain
public import RieszChaos.ProofsB.S3.MixGoodArith

/-!
# Arbitrary-multiplier eventual scale estimates

Every accepted eventual `predictionTarget / d` bound is re-proved with an
arbitrary fixed positive multiplier `lam`: `... <= lam * predictionTarget / d`.
All proofs keep the same positive exponent gaps and simply replace the
divisor `d` in `eventual_uniform_scale_bound` by `d / lam`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma div_div_scale (x lam d : ℝ) (hlam : lam ≠ 0) : x / (d / lam) = lam * x / d := by
  field_simp [hlam]

lemma eventual_cond1_scale (CMmean : ℝ) (hC : 0 ≤ CMmean) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CMmean * (N : ℝ) ^ predEta * (signH row N) ^ 2 ≤
        lam * predictionTarget row N j / 8 := by
  filter_upwards [eventual_uniform_scale_bound (C := CMmean) (c := 8 / lam) (ε := 1 / 20)
      hC (by positivity) (by norm_num)
      (p := fun row _ => 2 * (row.h : ℝ) - predEta)
      (q := fun row j => targetExp row j) gap_cond1,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE : CMmean * (N : ℝ) ^ predEta * (signH row N) ^ 2 =
      CMmean * lengthScale (2 * (row.h : ℝ) - predEta) N := by
    rw [mul_assoc, signH_sq_mul_rpow_eq row hN1 predEta]
  rw [hE, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond2_scale (CM : ℝ) (hC : 0 ≤ CM) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CM * (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) *
          (predictionRadii row N j) ^ (-2 + (row.d : ℝ)) ≤
        lam * predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := CM) (c := 16 / lam) (ε := predictionKappa / 2)
      hC (by positivity) (by linarith [predictionKappa_pos])
      (p := fun row j => targetExp row j + (predictionKappa - predDelta))
      (q := fun row j => targetExp row j) gap_cond2,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE : CM * (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) *
        (predictionRadii row N j) ^ (-2 + (row.d : ℝ)) =
      CM * ((N : ℝ) ^ predDelta * ((signH row N / (N : ℝ)) *
        (predictionRadii row N j) ^ (-2 + (row.d : ℝ)))) := by ring
  rw [hE, t_bind_eq row N j predDelta hN1, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond3_scale {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) ≤
        lam * predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := 1) (c := 16 / lam) (ε := 1 / 2)
      (by norm_num) (by positivity) (by norm_num)
      (p := fun row _ => (row.h : ℝ) + 1 - predDelta)
      (q := fun row j => targetExp row j) gap_cond3,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := t_hN_eq row N predDelta hN1
  rw [hE, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  simpa using hN' 

lemma eventual_cond4_scale {C2 : ℝ} (hC2 : 0 ≤ C2) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (Real.sqrt 3 * Real.sqrt (8 * C2)) *
          lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
            (predEta + predDelta) / 2) N ≤
        lam * predictionTarget row N j / 32 := by
  have hC : 0 ≤ Real.sqrt 3 * Real.sqrt (8 * C2) := by positivity
  filter_upwards [eventual_uniform_scale_bound (C := Real.sqrt 3 * Real.sqrt (8 * C2))
      (c := 32 / lam) (ε := 1 / 100) hC (by positivity) (by norm_num)
      (p := fun row j => 3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
        (predEta + predDelta) / 2)
      (q := fun row j => targetExp row j) gap_cond4,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  rw [predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond5_scale (Ccap : ℝ) (hC : 0 ≤ Ccap) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (2 / 3 * (2 * (1 / (N : ℝ)) *
            (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) *
            (N : ℝ) ^ predDelta) ≤
        lam * predictionTarget row N j / 32 := by
  filter_upwards [eventual_uniform_scale_bound (C := (4 / 3 : ℝ) * Ccap) (c := 32 / lam)
      (ε := predictionKappa / 2) (by positivity) (by positivity) (by linarith [predictionKappa_pos])
      (p := fun row j => targetExp row j + (predictionKappa - predDelta))
      (q := fun row j => targetExp row j) gap_cond2,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := t_bind_eq row N j predDelta hN1
  have hEq : (signH row N / predictionRadii row N j) *
        (2 / 3 * (2 * (1 / (N : ℝ)) *
          (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) *
          (N : ℝ) ^ predDelta) =
      ((4 / 3 : ℝ) * Ccap) *
        ((N : ℝ) ^ predDelta * ((signH row N / (N : ℝ)) *
          (predictionRadii row N j) ^ (-2 + (row.d : ℝ)))) := by
    have hLpos := predictionRadii_pos row hN1 j
    have hNne : (N : ℝ) ≠ 0 := by positivity
    have hpow : (predictionRadii row N j) ^ (-1 + (row.d : ℝ)) /
        predictionRadii row N j =
        (predictionRadii row N j) ^ (-2 + (row.d : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (predictionRadii row N j),
        ← Real.rpow_add hLpos]
      congr 1; ring
    calc (signH row N / predictionRadii row N j) *
          (2 / 3 * (2 * (1 / (N : ℝ)) *
            (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) *
            (N : ℝ) ^ predDelta)
        = ((4 / 3 : ℝ) * Ccap) * ((N : ℝ) ^ predDelta *
            ((signH row N / (N : ℝ)) *
              ((predictionRadii row N j) ^ (-1 + (row.d : ℝ)) /
                predictionRadii row N j))) := by
          field_simp [hNne, hLpos.ne']
          ring
      _ = ((4 / 3 : ℝ) * Ccap) * ((N : ℝ) ^ predDelta *
            ((signH row N / (N : ℝ)) *
              (predictionRadii row N j) ^ (-2 + (row.d : ℝ)))) := by
          rw [hpow]
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond6_scale (Cclose : ℝ) (hC : 0 ≤ Cclose) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (Cclose * (signH row N * (predictionRadii row N j) ^ (1 + (row.d : ℝ)))) ≤
        lam * predictionTarget row N j / 64 := by
  filter_upwards [eventual_uniform_scale_bound (C := Cclose) (c := 64 / lam) (ε := 1 / 10)
      hC (by positivity) (by norm_num)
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
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond7_scale (Ccap : ℝ) (hC : 0 ≤ Ccap) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (3 * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) ≤
        lam * predictionTarget row N j / 64 := by
  filter_upwards [eventual_uniform_scale_bound (C := 3 * Ccap) (c := 64 / lam)
      (ε := predictionKappa / 2) (by positivity) (by positivity)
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
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond8_scale (CQ : ℝ) (hC : 0 ≤ CQ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CQ * (signH row N) ^ 2 /
          ((N : ℝ) ^ 2 * (predictionRadii row N j) ^ 3) ≤
        lam * predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := CQ) (c := 16 / lam) (ε := 2 / 5)
      hC (by positivity) (by norm_num)
      (p := fun row j => 2 * (row.h : ℝ) + 2 - 3 * radiusExp row j)
      (q := fun row j => targetExp row j) gap_cond8,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := interp_Q_eq row N j hN1
  have hEq : CQ * (signH row N) ^ 2 /
        ((N : ℝ) ^ 2 * (predictionRadii row N j) ^ 3) =
      CQ * ((signH row N) ^ 2 / ((N : ℝ) ^ 2 * (predictionRadii row N j) ^ 3)) := by ring
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond9_scale (CE : ℝ) (hC : 0 ≤ CE) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * predictionRadii row N j) ≤
        lam * predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := CE) (c := 16 / lam) (ε := 1 / 2)
      hC (by positivity) (by norm_num)
      (p := fun row j => 2 * (row.h : ℝ) + 2 - radiusExp row j)
      (q := fun row j => targetExp row j) gap_cond9,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := interp_field_eq row N j hN1
  have hEq : CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * predictionRadii row N j) =
      CE * ((signH row N) ^ 2 / ((N : ℝ) ^ 2 * predictionRadii row N j)) := by ring
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond10_scale (Ccap : ℝ) (hC : 0 ≤ Ccap) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      2 * ((signH row N / predictionRadii row N j) *
          ((1 / (N : ℝ)) * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))))) ≤
        lam * predictionTarget row N j / 8 := by
  filter_upwards [eventual_uniform_scale_bound (C := 2 * Ccap) (c := 8 / lam)
      (ε := predictionKappa / 2) (by positivity) (by positivity)
      (by linarith [predictionKappa_pos])
      (p := fun row j => targetExp row j + predictionKappa)
      (q := fun row j => targetExp row j) gap_cond10,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := bias_term2_eq row N j hN1
  have hEq : 2 * ((signH row N / predictionRadii row N j) *
        ((1 / (N : ℝ)) * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))))) =
      (2 * Ccap) * ((signH row N / predictionRadii row N j) *
        ((predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) := by
    have hNne : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      positivity
    have hL := (predictionRadii_pos row hN1 j).ne'
    field_simp [hNne, hL]
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_cond11_scale {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          ((1 / (N : ℝ)) * (N : ℝ) ^ predDelta) ≤
        lam * predictionTarget row N j / 2048 := by
  filter_upwards [eventual_uniform_scale_bound (C := 1) (c := 2048 / lam) (ε := 1 / 10)
      (by norm_num) (by positivity) (by norm_num)
      (p := fun row j => (row.h : ℝ) - radiusExp row j + 1 - predDelta)
      (q := fun row j => targetExp row j) gap_cond11,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hEq := extra_bind_eq row N j hN1
  rw [hEq, predictionTarget_eq_lengthScale_target]
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  simpa using hN' 

lemma eventual_mix_bias1_scale (Cclose : ℝ) (hC : 0 ≤ Cclose) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (Cclose * (signH row N * (predictionRadii row N j) ^ (1 + (row.d : ℝ)))) ≤
        lam * predictionTarget row N j / 96 := by
  filter_upwards [eventual_uniform_scale_bound (C := Cclose) (c := 96 / lam) (ε := 1 / 10)
      hC (by positivity) (by norm_num)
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
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_mix_bias2_scale (Ccap : ℝ) (hC : 0 ≤ Ccap) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (3 * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) ≤
        lam * predictionTarget row N j / 96 := by
  filter_upwards [eventual_uniform_scale_bound (C := 3 * Ccap) (c := 96 / lam)
      (ε := predictionKappa / 2) (by positivity) (by positivity)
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
  have hN' := hN row hrow j
  rw [div_div_scale _ _ _ hlam.ne'] at hN'
  exact hN' 

lemma eventual_mix_bias3_scale (CQ : ℝ) (hCQ : 0 ≤ CQ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (2 * mixEta N * (CQ * (predictionRadii row N j) ^ (-2 : ℝ))) ≤
        lam * predictionTarget row N j / 96 := by
  filter_upwards [eventual_uniform_scale_bound (C := 2 * CQ) (c := 96 / lam)
      (ε := 1 / 10) (by positivity) (by positivity) (by norm_num)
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
    _ ≤ lam * lengthScale (targetExp row j) N / 96 := by
        have hN' := hN row hrow j
        rw [div_div_scale _ _ _ hlam.ne'] at hN'
        exact hN' 
    _ = lam * predictionTarget row N j / 96 := by rw [htarget]

end RieszChaos.ProofsB
