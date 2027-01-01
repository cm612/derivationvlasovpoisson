module

public import VPFPChaos.Tracking.Interface.A4
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A4 support: elementary arithmetic of `L, q, q', a`

The estimates of block A4 use `L = log(e+N)`, `q = ⌈L⌉`, `q' = q/(q-1)` and
`a = (L²/N)^{1/3}` for `N ≥ 2`.  This file collects the uniform arithmetic bounds:
`L > 1`, `q ≥ 2`, `q' > 1`, `a > 0`, `a⁻³ = N/L²`,
`a^{-3/q} ≤ e`, `a⁻¹ ≤ N`, hence `log(e+a⁻¹) ≤ L`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `L = log(e+N)` is positive for every `N`. -/
lemma trkA4_L_pos (N : ℕ) : 0 < trkA4_L N := by
  unfold trkA4_L
  apply Real.log_pos
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have he : (1 : ℝ) < Real.exp 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- For `N ≥ 2`, `L = log(e+N) > 1`. -/
lemma trkA4_L_gt_one {N : ℕ} (hN : 2 ≤ N) : 1 < trkA4_L N := by
  unfold trkA4_L
  have h1 : Real.log (Real.exp 1) < Real.log (Real.exp 1 + (N : ℝ)) := by
    apply Real.log_lt_log (Real.exp_pos 1)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  simpa using h1

/-- For `N ≥ 2`, `q = ⌈L⌉ ≥ 2`. -/
lemma trkA4_q_ge_two {N : ℕ} (hN : 2 ≤ N) : 2 ≤ trkA4_q N := by
  have hL := trkA4_L_gt_one hN
  have hq : ¬ trkA4_q N ≤ 1 := by
    intro hle
    have hLle : trkA4_L N ≤ (1 : ℝ) := by
      have := (Nat.ceil_le.mp hle)
      simpa [trkA4_q] using this
    linarith
  unfold trkA4_q at hq ⊢
  omega

/-- For `N ≥ 2`, `q` is positive as a real number. -/
lemma trkA4_q_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (trkA4_q N : ℝ) := by
  have hq := trkA4_q_ge_two hN
  exact_mod_cast (by omega : 0 < trkA4_q N)

/-- For `N ≥ 2`, `q - 1 > 0`. -/
lemma trkA4_q_sub_one_pos {N : ℕ} (hN : 2 ≤ N) :
    (0 : ℝ) < (trkA4_q N : ℝ) - 1 := by
  have hq := trkA4_q_ge_two hN
  have : (2 : ℝ) ≤ (trkA4_q N : ℝ) := by exact_mod_cast hq
  linarith

/-- For `N ≥ 2`, `q' = q/(q-1) > 1`. -/
lemma trkA4_q'_gt_one {N : ℕ} (hN : 2 ≤ N) : 1 < trkA4_q' N := by
  unfold trkA4_q'
  have hden : (0 : ℝ) < (trkA4_q N : ℝ) - 1 := trkA4_q_sub_one_pos hN
  rw [one_lt_div hden]
  have hq := trkA4_q_pos hN
  linarith

/-- For `N ≥ 2`, `q' > 0`. -/
lemma trkA4_q'_pos {N : ℕ} (hN : 2 ≤ N) : 0 < trkA4_q' N := by
  linarith [trkA4_q'_gt_one hN]

/-- `q' - 1 = 1/(q-1)`. -/
lemma trkA4_q'_sub_one {N : ℕ} (hN : 2 ≤ N) :
    trkA4_q' N - 1 = 1 / ((trkA4_q N : ℝ) - 1) := by
  unfold trkA4_q'
  have hden : (0 : ℝ) < (trkA4_q N : ℝ) - 1 := trkA4_q_sub_one_pos hN
  have hq := trkA4_q_pos hN
  field_simp [hden.ne']
  ring

/-- `1/q' + 1/q = 1`. -/
lemma trkA4_inv_q'_add_inv_q {N : ℕ} (hN : 2 ≤ N) :
    1 / trkA4_q' N + 1 / (trkA4_q N : ℝ) = 1 := by
  unfold trkA4_q'
  have hden : (0 : ℝ) < (trkA4_q N : ℝ) - 1 := trkA4_q_sub_one_pos hN
  have hq : (0 : ℝ) < (trkA4_q N : ℝ) := trkA4_q_pos hN
  field_simp [hden.ne', hq.ne']
  ring

/-- `(q' - 1)/q' = 1/q`. -/
lemma trkA4_q'_sub_one_mul_inv {N : ℕ} (hN : 2 ≤ N) :
    (trkA4_q' N - 1) * (1 / trkA4_q' N) = 1 / (trkA4_q N : ℝ) := by
  rw [trkA4_q'_sub_one hN]
  unfold trkA4_q'
  have hden : (0 : ℝ) < (trkA4_q N : ℝ) - 1 := trkA4_q_sub_one_pos hN
  have hq : (0 : ℝ) < (trkA4_q N : ℝ) := trkA4_q_pos hN
  field_simp [hden.ne', hq.ne']

/-- For `N ≥ 2`, `a = (L²/N)^{1/3} > 0`. -/
lemma trkA4_a_pos {N : ℕ} (hN : 2 ≤ N) : 0 < trkA4_a N := by
  unfold trkA4_a
  have hL := trkA4_L_pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase : 0 < (trkA4_L N) ^ 2 / (N : ℝ) := by positivity
  exact Real.rpow_pos_of_pos hbase _

/-- `a³ = L²/N`. -/
lemma trkA4_a_cube {N : ℕ} (hN : 2 ≤ N) :
    (trkA4_a N) ^ (3 : ℝ) = (trkA4_L N) ^ 2 / (N : ℝ) := by
  have hL := trkA4_L_pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase : 0 ≤ (trkA4_L N) ^ 2 / (N : ℝ) := by positivity
  unfold trkA4_a
  rw [← Real.rpow_mul hbase]
  norm_num

/-- `a⁻³ = N/L²`. -/
lemma trkA4_a_rpow_neg_three {N : ℕ} (hN : 2 ≤ N) :
    (trkA4_a N) ^ (-(3 : ℝ)) = (N : ℝ) / (trkA4_L N) ^ 2 := by
  have ha := trkA4_a_pos hN
  have hL := trkA4_L_pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.rpow_neg ha.le]
  rw [trkA4_a_cube hN]
  field_simp [hL.ne', hNpos.ne']

/-- `a⁻¹ = (N/L²)^{1/3}`. -/
lemma trkA4_a_inv_eq_rpow {N : ℕ} (hN : 2 ≤ N) :
    (trkA4_a N)⁻¹ = ((N : ℝ) / (trkA4_L N) ^ 2) ^ (1 / 3 : ℝ) := by
  have ha := trkA4_a_pos hN
  have hL := trkA4_L_pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase : 0 ≤ (N : ℝ) / (trkA4_L N) ^ 2 := by positivity
  have hinv : (trkA4_a N)⁻¹ = (trkA4_a N) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
  rw [hinv]
  have hcube : (trkA4_a N) ^ (-(1 : ℝ)) =
      ((trkA4_a N) ^ (-(3 : ℝ))) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul ha.le]
    congr 1
    norm_num
  rw [hcube, trkA4_a_rpow_neg_three hN]

/-- For `N ≥ 2`, `a⁻¹ ≤ N`. -/
lemma trkA4_a_inv_le_N {N : ℕ} (hN : 2 ≤ N) : (trkA4_a N)⁻¹ ≤ (N : ℝ) := by
  have hL := trkA4_L_gt_one hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL2 : 1 < (trkA4_L N) ^ 2 := by nlinarith
  have hbase : 0 ≤ (N : ℝ) / (trkA4_L N) ^ 2 := by positivity
  have hN3 : 0 ≤ (N : ℝ) ^ (3 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hle : (N : ℝ) / (trkA4_L N) ^ 2 ≤ (N : ℝ) ^ (3 : ℝ) := by
    have hle_nat : (N : ℝ) / (trkA4_L N) ^ 2 ≤ (N : ℝ) ^ (3 : ℕ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (trkA4_L N) ^ 2)]
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN_le_N3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        nlinarith [hNpos, hN_ge2, sq_nonneg (N : ℝ)]
      have hprod := mul_le_mul_of_nonneg_left hL2.le
        (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)
      nlinarith [hN_le_N3, hprod]
    simpa using hle_nat
  have hstep : ((N : ℝ) / (trkA4_L N) ^ 2) ^ (1 / 3 : ℝ) ≤
      ((N : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hbase hle (by norm_num)
  have hright : ((N : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_mul hNpos.le]
    norm_num
  rw [trkA4_a_inv_eq_rpow hN]
  exact hstep.trans_eq hright

/-- For `N ≥ 2`, `log(e + a⁻¹) ≤ L`. -/
lemma trkA4_log_exp_add_a_inv_le_L {N : ℕ} (hN : 2 ≤ N) :
    Real.log (Real.exp 1 + (trkA4_a N)⁻¹) ≤ trkA4_L N := by
  unfold trkA4_L
  apply Real.log_le_log
  · have := inv_pos.mpr (trkA4_a_pos hN)
    have he := Real.exp_pos 1
    positivity
  · linarith [trkA4_a_inv_le_N hN]

/-- For `N ≥ 2`, `a^{-3/q} ≤ e`. -/
lemma trkA4_a_rpow_neg_three_div_q_le {N : ℕ} (hN : 2 ≤ N) :
    (trkA4_a N) ^ (-(3 : ℝ) / (trkA4_q N : ℝ)) ≤ Real.exp 1 := by
  have ha := trkA4_a_pos hN
  have hL := trkA4_L_gt_one hN
  have hLpos := trkA4_L_pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq := trkA4_q_pos hN
  have hqge : trkA4_L N ≤ (trkA4_q N : ℝ) := by
    simpa [trkA4_q] using (Nat.le_ceil (trkA4_L N))
  have hbase_pos : 0 < (N : ℝ) / (trkA4_L N) ^ 2 := by positivity
  have hexp_eq : (trkA4_a N) ^ (-(3 : ℝ) / (trkA4_q N : ℝ)) =
      ((N : ℝ) / (trkA4_L N) ^ 2) ^ (1 / (trkA4_q N : ℝ)) := by
    have hdiv : -(3 : ℝ) / (trkA4_q N : ℝ) = (-(3 : ℝ)) * (1 / (trkA4_q N : ℝ)) := by
      ring
    rw [hdiv]
    rw [Real.rpow_mul ha.le]
    rw [trkA4_a_rpow_neg_three hN]
  rw [hexp_eq]
  rw [Real.rpow_def_of_pos hbase_pos]
  apply Real.exp_le_exp.mpr
  have hlog_base : Real.log ((N : ℝ) / (trkA4_L N) ^ 2) ≤ Real.log (N : ℝ) := by
    apply Real.log_le_log hbase_pos
    have hL2 : 1 ≤ (trkA4_L N) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (trkA4_L N) ^ 2)]
    nlinarith [hNpos, hL2]
  have hlogN_le : Real.log (N : ℝ) ≤ trkA4_L N := by
    unfold trkA4_L
    apply Real.log_le_log hNpos
    have := (Real.exp_pos 1).le
    linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hinvq_nn : 0 ≤ 1 / (trkA4_q N : ℝ) := by positivity
  have hprod_le : (1 / (trkA4_q N : ℝ)) * Real.log (N : ℝ) ≤ 1 := by
    have h1 : (1 / (trkA4_q N : ℝ)) * Real.log (N : ℝ) ≤
        (1 / (trkA4_q N : ℝ)) * trkA4_L N :=
      mul_le_mul_of_nonneg_left hlogN_le hinvq_nn
    have h2 : (1 / (trkA4_q N : ℝ)) * trkA4_L N ≤ 1 := by
      rw [one_div, inv_mul_eq_div, div_le_one hq]
      exact hqge
    exact h1.trans h2
  have hlog_mul : Real.log ((N : ℝ) / (trkA4_L N) ^ 2) * (1 / (trkA4_q N : ℝ)) =
      (1 / (trkA4_q N : ℝ)) * Real.log ((N : ℝ) / (trkA4_L N) ^ 2) := by ring
  rw [hlog_mul]
  calc (1 / (trkA4_q N : ℝ)) * Real.log ((N : ℝ) / (trkA4_L N) ^ 2)
      ≤ (1 / (trkA4_q N : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_base hinvq_nn
    _ ≤ 1 := hprod_le

/-- If `0 ≤ x ≤ U` and `p ≥ 1`, then `x^p ≤ U^{p-1} x`. -/
lemma trkA4_rpow_le_const_mul_of_le {x U p : ℝ} (hx : 0 ≤ x) (hxU : x ≤ U)
    (hp : 1 ≤ p) : x ^ p ≤ U ^ (p - 1) * x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hp0 : p ≠ 0 := by linarith
    rw [Real.zero_rpow hp0]
    simp
  · have hUp : 0 ≤ U := le_trans hx hxU
    have hpow : x ^ (p - 1) ≤ U ^ (p - 1) :=
      Real.rpow_le_rpow hx hxU (by linarith)
    calc x ^ p = x ^ ((p - 1) + 1) := by ring_nf
      _ = x ^ (p - 1) * x ^ (1 : ℝ) := by
          rw [Real.rpow_add hxpos]
      _ = x ^ (p - 1) * x := by rw [Real.rpow_one]
      _ ≤ U ^ (p - 1) * x := mul_le_mul_of_nonneg_right hpow hx

end VPFPChaos.Tracking.A4
