module

public import RieszChaos.ProofsB.S3.GoodMainBase

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

noncomputable def predDelta : ℝ := predictionKappa / 4
noncomputable def predEta : ℝ := predictionKappa / 16

lemma predDelta_pos : 0 < predDelta := by
  unfold predDelta predictionKappa; norm_num
lemma predEta_pos : 0 < predEta := by
  unfold predEta predictionKappa; norm_num
lemma predDelta_lt_kappa : predDelta < predictionKappa := by
  unfold predDelta predictionKappa; norm_num

lemma eventual_const_mul_lengthScale_le_of_gap {C ε p q : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hgap : q + ε ≤ p) :
    ∀ᶠ N : ℕ in atTop, C * lengthScale p N ≤ lengthScale q N := by
  filter_upwards [eventual_const_mul_lengthScale_le (p := ε) (q := 0) (C := C) hC
      (by simpa using hε), eventually_ge_atTop 1] with N hN hN1
  have hN' : C * lengthScale ε N ≤ 1 := by simpa [lengthScale] using hN
  have hp_le : lengthScale p N ≤ lengthScale (q + ε) N := by
    unfold lengthScale
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
    linarith
  have hql : lengthScale (q + ε) N = lengthScale ε N * lengthScale q N := by
    rw [lengthScale_mul ε q hN1]
    congr 1; ring
  rw [hql] at hp_le
  have hq_nonneg : 0 ≤ lengthScale q N := lengthScale_nonneg q hN1
  calc C * lengthScale p N ≤ C * (lengthScale ε N * lengthScale q N) :=
        mul_le_mul_of_nonneg_left hp_le hC
    _ = (C * lengthScale ε N) * lengthScale q N := by ring
    _ ≤ 1 * lengthScale q N := mul_le_mul_of_nonneg_right hN' hq_nonneg
    _ = lengthScale q N := one_mul _

lemma eventual_const_mul_lengthScale_le_div_of_gap {C c ε p q : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hε : 0 < ε) (hgap : q + ε ≤ p) :
    ∀ᶠ N : ℕ in atTop, C * lengthScale p N ≤ lengthScale q N / c := by
  filter_upwards [eventual_const_mul_lengthScale_le_of_gap (C := c * C) (ε := ε) (p := p) (q := q)
    (by positivity) hε hgap] with N hN
  rw [le_div_iff₀ hc]
  calc C * lengthScale p N * c = c * C * lengthScale p N := by ring
    _ ≤ lengthScale q N := hN

lemma gap_cond1 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (1 / 20 : ℝ) ≤ 2 * (row.h : ℝ) - predEta := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, predictionA0, predictionA1, predictionKappa, predEta,
      scalesRowSubcritical, scalesRowCoulomb]


lemma eventual_uniform_scale_bound {C c ε : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hε : 0 < ε)
    (p q : ScalesRow → Fin 2 → ℝ)
    (hgap : ∀ row, IsSignScaleRow row → ∀ j : Fin 2, q row j + ε ≤ p row j) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      C * lengthScale (p row j) N ≤ lengthScale (q row j) N / c := by
  filter_upwards [eventual_const_mul_lengthScale_le (p := ε) (q := 0) (C := c * C)
      (by positivity) (by simpa using hε), eventually_ge_atTop 1] with N hN hN1
  have hN' : c * C * lengthScale ε N ≤ 1 := by simpa [lengthScale] using hN
  intro row hrow j
  have hp_le : lengthScale (p row j) N ≤ lengthScale (q row j + ε) N := by
    unfold lengthScale
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
    linarith [hgap row hrow j]
  have hql : lengthScale (q row j + ε) N = lengthScale ε N * lengthScale (q row j) N := by
    rw [lengthScale_mul ε (q row j) hN1]
    congr 1; ring
  rw [hql] at hp_le
  have hq_nonneg : 0 ≤ lengthScale (q row j) N := lengthScale_nonneg _ hN1
  have hfinal : C * lengthScale (p row j) N * c ≤ lengthScale (q row j) N := by
    calc C * lengthScale (p row j) N * c
        ≤ C * (lengthScale ε N * lengthScale (q row j) N) * c := by
          gcongr
      _ = (c * C * lengthScale ε N) * lengthScale (q row j) N := by ring
      _ ≤ 1 * lengthScale (q row j) N := mul_le_mul_of_nonneg_right hN' hq_nonneg
      _ = lengthScale (q row j) N := one_mul _
  rw [le_div_iff₀ hc]
  exact hfinal

lemma gap_cond2 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + predictionKappa / 2 ≤
        targetExp row j + (predictionKappa - predDelta) := by
  intro row hrow j
  have h : predDelta = predictionKappa / 4 := rfl
  linarith [predDelta_lt_kappa]

lemma gap_cond3 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (1 / 2 : ℝ) ≤ (row.h : ℝ) + 1 - predDelta := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, predictionA0, predictionA1, predictionKappa, predDelta,
      scalesRowSubcritical, scalesRowCoulomb]

lemma gap_cond4 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (1 / 100 : ℝ) ≤
        3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 - (predEta + predDelta) / 2 := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, radiusExp, predictionA0, predictionA1, predictionKappa, predEta, predDelta,
      scalesRowSubcritical, scalesRowCoulomb]

lemma gap_cond6 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (1 / 10 : ℝ) ≤
        2 * (row.h : ℝ) + (row.d : ℝ) * radiusExp row j := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, radiusExp, predictionA0, predictionA1, predictionKappa,
      scalesRowSubcritical, scalesRowCoulomb]

lemma gap_cond7 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + predictionKappa / 2 ≤ targetExp row j + predictionKappa := by
  intro row hrow j
  linarith [predictionKappa_pos]

lemma gap_cond8 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (2 / 5 : ℝ) ≤
        2 * (row.h : ℝ) + 2 - 3 * radiusExp row j := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, radiusExp, predictionA0, predictionA1, predictionKappa,
      scalesRowSubcritical, scalesRowCoulomb]

lemma gap_cond9 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (1 / 2 : ℝ) ≤ 2 * (row.h : ℝ) + 2 - radiusExp row j := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, radiusExp, predictionA0, predictionA1, predictionKappa,
      scalesRowSubcritical, scalesRowCoulomb]

lemma gap_cond10 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + predictionKappa / 2 ≤ targetExp row j + predictionKappa := by
  intro row hrow j
  linarith [predictionKappa_pos]

lemma eventual_cond1 (CMmean : ℝ) (hC : 0 ≤ CMmean) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CMmean * (N : ℝ) ^ predEta * (signH row N) ^ 2 ≤
        predictionTarget row N j / 8 := by
  filter_upwards [eventual_uniform_scale_bound (C := CMmean) (c := 8) (ε := 1 / 20)
      hC (by norm_num) (by norm_num)
      (p := fun row _ => 2 * (row.h : ℝ) - predEta)
      (q := fun row j => targetExp row j) gap_cond1,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE : CMmean * (N : ℝ) ^ predEta * (signH row N) ^ 2 =
      CMmean * lengthScale (2 * (row.h : ℝ) - predEta) N := by
    rw [mul_assoc, signH_sq_mul_rpow_eq row hN1 predEta]
  rw [hE, predictionTarget_eq_lengthScale_target]
  exact hN row hrow j

lemma eventual_cond2 (CM : ℝ) (hC : 0 ≤ CM) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CM * (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) *
          (predictionRadii row N j) ^ (-2 + (row.d : ℝ)) ≤
        predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := CM) (c := 16) (ε := predictionKappa / 2)
      hC (by norm_num) (by linarith [predictionKappa_pos])
      (p := fun row j => targetExp row j + (predictionKappa - predDelta))
      (q := fun row j => targetExp row j) gap_cond2,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE : CM * (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) *
        (predictionRadii row N j) ^ (-2 + (row.d : ℝ)) =
      CM * ((N : ℝ) ^ predDelta * ((signH row N / (N : ℝ)) *
        (predictionRadii row N j) ^ (-2 + (row.d : ℝ)))) := by ring
  rw [hE, t_bind_eq row N j predDelta hN1, predictionTarget_eq_lengthScale_target]
  exact hN row hrow j

lemma eventual_cond3 :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) ≤
        predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := 1) (c := 16) (ε := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
      (p := fun row _ => (row.h : ℝ) + 1 - predDelta)
      (q := fun row j => targetExp row j) gap_cond3,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := t_hN_eq row N predDelta hN1
  rw [hE, predictionTarget_eq_lengthScale_target]
  simpa using hN row hrow j

lemma eventual_cond5 (Ccap : ℝ) (hC : 0 ≤ Ccap) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (2 / 3 * (2 * (1 / (N : ℝ)) *
            (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) *
            (N : ℝ) ^ predDelta) ≤
        predictionTarget row N j / 32 := by
  filter_upwards [eventual_uniform_scale_bound (C := (4 / 3 : ℝ) * Ccap) (c := 32)
      (ε := predictionKappa / 2) (by positivity) (by norm_num) (by linarith [predictionKappa_pos])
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
  exact hN row hrow j

lemma eventual_cond6 (Cclose : ℝ) (hC : 0 ≤ Cclose) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (Cclose * (signH row N * (predictionRadii row N j) ^ (1 + (row.d : ℝ)))) ≤
        predictionTarget row N j / 64 := by
  filter_upwards [eventual_uniform_scale_bound (C := Cclose) (c := 64) (ε := 1 / 10)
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

lemma eventual_cond7 (Ccap : ℝ) (hC : 0 ≤ Ccap) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          (3 * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) ≤
        predictionTarget row N j / 64 := by
  filter_upwards [eventual_uniform_scale_bound (C := 3 * Ccap) (c := 64)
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

lemma eventual_cond8 (CQ : ℝ) (hC : 0 ≤ CQ) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CQ * (signH row N) ^ 2 /
          ((N : ℝ) ^ 2 * (predictionRadii row N j) ^ 3) ≤
        predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := CQ) (c := 16) (ε := 2 / 5)
      hC (by norm_num) (by norm_num)
      (p := fun row j => 2 * (row.h : ℝ) + 2 - 3 * radiusExp row j)
      (q := fun row j => targetExp row j) gap_cond8,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := interp_Q_eq row N j hN1
  have hEq : CQ * (signH row N) ^ 2 /
        ((N : ℝ) ^ 2 * (predictionRadii row N j) ^ 3) =
      CQ * ((signH row N) ^ 2 / ((N : ℝ) ^ 2 * (predictionRadii row N j) ^ 3)) := by ring
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  exact hN row hrow j

lemma eventual_cond9 (CE : ℝ) (hC : 0 ≤ CE) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * predictionRadii row N j) ≤
        predictionTarget row N j / 16 := by
  filter_upwards [eventual_uniform_scale_bound (C := CE) (c := 16) (ε := 1 / 2)
      hC (by norm_num) (by norm_num)
      (p := fun row j => 2 * (row.h : ℝ) + 2 - radiusExp row j)
      (q := fun row j => targetExp row j) gap_cond9,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hE := interp_field_eq row N j hN1
  have hEq : CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * predictionRadii row N j) =
      CE * ((signH row N) ^ 2 / ((N : ℝ) ^ 2 * predictionRadii row N j)) := by ring
  rw [hEq, hE, predictionTarget_eq_lengthScale_target]
  exact hN row hrow j

lemma eventual_cond10 (Ccap : ℝ) (hC : 0 ≤ Ccap) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      2 * ((signH row N / predictionRadii row N j) *
          ((1 / (N : ℝ)) * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))))) ≤
        predictionTarget row N j / 8 := by
  filter_upwards [eventual_uniform_scale_bound (C := 2 * Ccap) (c := 8)
      (ε := predictionKappa / 2) (by positivity) (by norm_num)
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
  exact hN row hrow j

lemma inv_sq_N_eq_lengthScale (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) ^ 2)⁻¹ = lengthScale 2 N := by
  rw [sq_eq_lengthScale N]
  simpa using lengthScale_inv (-2 : ℝ) hN

end RieszChaos

