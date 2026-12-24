module

public import ChaosF.Section3.Proofs.GtGridValid

/-! # Monotone bounds and exponents for the tests of `gg_all` (`GtAllExp`)

`gt_mq g = (lU/B + 1) B³ min(1,U)³` is the expression of `gg_mass`. For `B > 0` it equals
`B² (lU + B) min(1,U)³`, which is monotone under the domination of `gt_grid_valid`
(`gt_mq_dom`). The width functions of the fields are bounded by `gt_mq_width`, and the
resulting powers of `N` are bounded by `gt_N_fam` and `gt_N_short`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The one-mark mass expression of `gg_mass`. -/
noncomputable def gt_mq (g : GTest) : ℝ := (g.l * g.U / g.B + 1) * g.B ^ 3 * (min 1 g.U) ^ 3

lemma gt_mq_eq (g : GTest) (hB : g.B ≠ 0) :
    gt_mq g = g.B ^ 2 * (g.l * g.U + g.B) * (min 1 g.U) ^ 3 := by
  unfold gt_mq
  field_simp

lemma gt_min_cube {U : ℝ} (hU : 0 < U) :
    (min 1 U) ^ 3 = (min (U ^ (3 / 2 : ℝ)) 1) ^ 2 := by
  have hsq : (U ^ (3 / 2 : ℝ)) ^ 2 = U ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le]
    norm_num
  rcases le_total U 1 with h | h
  · have h1 : U ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hU.le h (by norm_num)
    rw [min_eq_right h, min_eq_left h1, hsq]
  · have h1 : 1 ≤ U ^ (3 / 2 : ℝ) := Real.one_le_rpow h (by norm_num)
    rw [min_eq_left h, min_eq_right h1]
    norm_num

lemma gt_min_mono {U U' : ℝ} (hU : 0 ≤ U) (hU' : U' ≤ 2 * U) (hU'0 : 0 ≤ U') :
    min 1 U' ≤ 2 * min 1 U := by
  rcases le_total U' 1 with h | h
  · rw [min_eq_right h]
    rcases le_total U 1 with h2 | h2
    · rw [min_eq_right h2]; linarith
    · rw [min_eq_left h2]; linarith
  · rw [min_eq_left h]
    rcases le_total U 1 with h2 | h2
    · rw [min_eq_right h2]; linarith
    · rw [min_eq_left h2]; linarith

/-- Domination of the mass expression: the dominating test costs at most `128` times. -/
lemma gt_mq_dom {g g' : GTest} (hB : 0 < g.B) (hBU : g.B ≤ g.U) (hl : 0 ≤ g.l)
    (hB' : 0 < g'.B) (hl' : 0 ≤ g'.l) (hB'2 : g'.B ≤ 2 * g.B) (hU'2 : g'.U ≤ 2 * g.U)
    (hB'U' : g'.B ≤ g'.U) (hll : g'.l ≤ 2 * g.l + g.B / g.U) :
    gt_mq g' ≤ 128 * gt_mq g := by
  have hU : 0 < g.U := lt_of_lt_of_le hB hBU
  have hU' : 0 < g'.U := lt_of_lt_of_le hB' hB'U'
  rw [gt_mq_eq g hB.ne', gt_mq_eq g' hB'.ne']
  have hA : 0 ≤ g.l * g.U + g.B := by positivity
  have hA' : 0 ≤ g'.l * g'.U + g'.B := by positivity
  have hdiv : g.B / g.U * g.U = g.B := div_mul_cancel₀ _ hU.ne'
  have hcoef : 0 ≤ 2 * g.l + g.B / g.U := by
    have : 0 ≤ g.B / g.U := div_nonneg hB.le hU.le
    linarith
  have hlU : g'.l * g'.U ≤ 4 * (g.l * g.U) + 2 * g.B := by
    have h1 : g'.l * g'.U ≤ (2 * g.l + g.B / g.U) * g'.U :=
      mul_le_mul_of_nonneg_right hll hU'.le
    have h2 : (2 * g.l + g.B / g.U) * g'.U ≤ (2 * g.l + g.B / g.U) * (2 * g.U) :=
      mul_le_mul_of_nonneg_left hU'2 hcoef
    have e : (2 * g.l + g.B / g.U) * (2 * g.U) = 4 * (g.l * g.U) + 2 * g.B := by
      have := hdiv
      linear_combination 2 * this
    linarith
  have hA4 : g'.l * g'.U + g'.B ≤ 4 * (g.l * g.U + g.B) := by linarith
  have hm : min 1 g'.U ≤ 2 * min 1 g.U := gt_min_mono hU.le hU'2 hU'.le
  have hm0 : 0 ≤ min 1 g'.U := le_min zero_le_one hU'.le
  have h1 : g'.B ^ 2 ≤ 4 * g.B ^ 2 := by nlinarith
  have h3 : (min 1 g'.U) ^ 3 ≤ 8 * (min 1 g.U) ^ 3 := by
    have := pow_le_pow_left₀ hm0 hm 3
    nlinarith
  calc g'.B ^ 2 * (g'.l * g'.U + g'.B) * (min 1 g'.U) ^ 3
      ≤ (4 * g.B ^ 2) * (4 * (g.l * g.U + g.B)) * (8 * (min 1 g.U) ^ 3) :=
        mul_le_mul (mul_le_mul h1 hA4 hA' (by positivity)) h3 (by positivity) (by positivity)
    _ = 128 * (g.B ^ 2 * (g.l * g.U + g.B) * (min 1 g.U) ^ 3) := by ring

lemma gt_width_mul {U b : ℝ} (hU : 0 < U) (h : ℝ) :
    min h (b / min (U ^ (3 / 2 : ℝ)) 1) * min (U ^ (3 / 2 : ℝ)) 1 ≤ b := by
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 :=
    lt_min (Real.rpow_pos_of_pos hU _) zero_lt_one
  calc min h (b / min (U ^ (3 / 2 : ℝ)) 1) * min (U ^ (3 / 2 : ℝ)) 1
      ≤ (b / min (U ^ (3 / 2 : ℝ)) 1) * min (U ^ (3 / 2 : ℝ)) 1 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le
    _ = b := div_mul_cancel₀ _ hm.ne'

/-- The one-mark expression of a width `B ≤ H₂` with `B min(U^{3/2},1) ≤ bb` and `lU ≤ H₁`. -/
lemma gt_mq_width {l U B H1 H2 bb : ℝ} (hU : 0 < U) (hl : 0 ≤ l) (hB0 : 0 ≤ B)
    (hlU : l * U ≤ H1) (hBH : B ≤ H2) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2)
    (hBm : B * min (U ^ (3 / 2 : ℝ)) 1 ≤ bb) :
    B ^ 2 * (l * U + B) * (min 1 U) ^ 3 ≤ (H1 + H2) * bb ^ 2 := by
  rw [gt_min_cube hU]
  have hm : 0 ≤ min (U ^ (3 / 2 : ℝ)) 1 := le_min (Real.rpow_nonneg hU.le _) zero_le_one
  have e : B ^ 2 * (l * U + B) * (min (U ^ (3 / 2 : ℝ)) 1) ^ 2
      = (l * U + B) * (B * min (U ^ (3 / 2 : ℝ)) 1) ^ 2 := by ring
  rw [e]
  have hbb : 0 ≤ bb := le_trans (mul_nonneg hB0 hm) hBm
  have h1 : l * U + B ≤ H1 + H2 := by linarith
  have h2 : (B * min (U ^ (3 / 2 : ℝ)) 1) ^ 2 ≤ bb ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hB0 hm) hBm 2
  have hA : 0 ≤ l * U + B := by positivity
  exact mul_le_mul h1 h2 (sq_nonneg _) (by linarith)

/-- The exponent bound of the width families `B = 10⁴ min(N^x, b/min(U^{3/2},1))` with `b = N^y`. -/
lemma gt_N_fam (N : ℕ) (hN : 1 ≤ N) (x y : ℝ) (hxy : 1 + x + 2 * y ≤ 0) :
    (N : ℝ) * ((sc x N + 10000 * sc x N) * (10000 * sc y N) ^ 2) ≤ 10 ^ 13 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key : (N : ℝ) * ((sc x N + 10000 * sc x N) * (10000 * sc y N) ^ 2)
      = (1 + 10000) * 10000 ^ 2 * (N : ℝ) ^ (1 + x + 2 * y) := by
    unfold sc
    have h2 : ((N : ℝ) ^ y) ^ 2 = (N : ℝ) ^ (2 * y) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
      ring_nf
    have h3 : (N : ℝ) ^ (1 + x + 2 * y) = (N : ℝ) * (N : ℝ) ^ x * (N : ℝ) ^ (2 * y) := by
      rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    rw [h3, ← h2]
    ring
  rw [key]
  have hp : (N : ℝ) ^ (1 + x + 2 * y) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 hxy
  have : (0 : ℝ) ≤ (1 + 10000) * 10000 ^ 2 := by norm_num
  nlinarith

lemma gt_rpow_sq (N : ℝ) (hN : 0 < N) (a : ℝ) : (N ^ a) ^ 2 = N ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  push_cast
  ring

lemma gt_rpow_cube (N : ℝ) (hN : 0 < N) (a : ℝ) : (N ^ a) ^ 3 = N ^ (3 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  push_cast
  ring

/-- The short test: `B = 10⁴ x / min(1,U)` with `x = N^{h_s + d_s}`; its expression is at most
`10⁸ x² N^{h_s} + 10¹² x³`. -/
lemma gt_M_short {U l : ℝ} (N : ℕ) (hU : 0 < U) (hl : 0 ≤ l) (hlU : l * U ≤ sc ehs N) :
    (10000 * (sc (ehs + eds) N / min 1 U)) ^ 2 * (l * U + 10000 * (sc (ehs + eds) N / min 1 U))
        * (min 1 U) ^ 3
      ≤ 10 ^ 8 * (sc (ehs + eds) N) ^ 2 * sc ehs N + 10 ^ 12 * (sc (ehs + eds) N) ^ 3 := by
  set x := sc (ehs + eds) N with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; unfold sc
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hm : 0 < min 1 U := lt_min zero_lt_one hU
  have hm1 : min 1 U ≤ 1 := min_le_left _ _
  set m := min 1 U with hmdef
  have e1 : (10000 * (x / m)) ^ 2 * m ^ 3 = 10 ^ 8 * x ^ 2 * m := by
    field_simp
    ring
  have e2 : (10000 * (x / m)) ^ 3 * m ^ 3 = 10 ^ 12 * x ^ 3 := by
    field_simp
    ring
  have hB : (10000 * (x / m)) ^ 2 * (l * U + 10000 * (x / m)) * m ^ 3
      = (10000 * (x / m)) ^ 2 * m ^ 3 * (l * U) + (10000 * (x / m)) ^ 3 * m ^ 3 := by ring
  rw [hB, e1, e2]
  have hlm : m * (l * U) ≤ sc ehs N := by
    have : m * (l * U) ≤ 1 * (l * U) :=
      mul_le_mul_of_nonneg_right hm1 (mul_nonneg hl hU.le)
    linarith
  have hx2 : 0 ≤ 10 ^ 8 * x ^ 2 := by positivity
  have : 10 ^ 8 * x ^ 2 * m * (l * U) ≤ 10 ^ 8 * x ^ 2 * sc ehs N := by
    have := mul_le_mul_of_nonneg_left hlm hx2
    linarith [this, show 10 ^ 8 * x ^ 2 * m * (l * U) = 10 ^ 8 * x ^ 2 * (m * (l * U)) by ring]
  linarith
  
lemma gt_N_short (N : ℕ) (hN : 1 ≤ N) (hs : 1 + 3 * ehs + 2 * eds ≤ 0) (hd : eds ≤ 0) :
    (N : ℝ) * (10 ^ 8 * (sc (ehs + eds) N) ^ 2 * sc ehs N + 10 ^ 12 * (sc (ehs + eds) N) ^ 3)
      ≤ 10 ^ 8 + 10 ^ 12 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have k1 : (N : ℝ) * ((sc (ehs + eds) N) ^ 2 * sc ehs N) = (N : ℝ) ^ (1 + (3 * ehs + 2 * eds)) := by
    unfold sc
    rw [gt_rpow_sq _ hN0, show (1 + (3 * ehs + 2 * eds)) = 1 + (2 * (ehs + eds) + ehs) by ring,
      Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
  have k2 : (N : ℝ) * (sc (ehs + eds) N) ^ 3 = (N : ℝ) ^ (1 + 3 * (ehs + eds)) := by
    unfold sc
    rw [gt_rpow_cube _ hN0, show (1 + 3 * (ehs + eds)) = 1 + 3 * (ehs + eds) by ring,
      Real.rpow_add hN0, Real.rpow_one]
  have p1 : (N : ℝ) ^ (1 + (3 * ehs + 2 * eds)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have p2 : (N : ℝ) ^ (1 + 3 * (ehs + eds)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have : (N : ℝ) * (10 ^ 8 * (sc (ehs + eds) N) ^ 2 * sc ehs N + 10 ^ 12 * (sc (ehs + eds) N) ^ 3)
      = 10 ^ 8 * ((N : ℝ) * ((sc (ehs + eds) N) ^ 2 * sc ehs N)) + 10 ^ 12 * ((N : ℝ) * (sc (ehs + eds) N) ^ 3) := by ring
  rw [this, k1, k2]
  nlinarith

end ChaosF.Proofs
