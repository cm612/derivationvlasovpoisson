module

public import ChaosF.Section3.Proofs.GtOmitF3

/-! # Masses of the omitted tests (`GtOmitF3b`): the middle width

For the tests of the class `tracks_mid` the width is `B = 10⁴ midWidth N U`, with
`midWidth N U = min(sc ehe, c₁ + c₂ / min(U^{3/2}, 1))`, where `c₁ = N^{eB aStar}` and
`c₂ = N^{eb + aStar/2 · eP}`. We prove the mass bound `N · gt_mq ≤ 10^13 N^{1+eh0+2 eB lStar}`
and the velocity bound `N · (…) ≤ 10^13 (1 + c³) N^{1+eh0+2eb}`. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- Products of powers: `N · N^x · (N^y)² · (N^z)³ = N^{1+x+2y+3z}`. -/
lemma gf_pow5 {N : ℕ} (hN : 1 ≤ N) (x y z : ℝ) :
    (N : ℝ) * sc x N * (sc y N) ^ 2 * (sc z N) ^ 3 = (N : ℝ) ^ (1 + x + 2 * y + 3 * z) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [show 1 + x + 2 * y + 3 * z = (1 + x + 2 * y) + 3 * z by ring, Real.rpow_add hN0,
    gf_pow_id hN, ← gt_rpow_cube _ hN0 z]
  unfold sc
  ring

/-- `N · N^x · (N^y)² = N^{1+x+2y}`. -/
lemma gf_pow3 {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    (N : ℝ) * sc x N * (sc y N) ^ 2 = (N : ℝ) ^ (1 + x + 2 * y) := by
  unfold sc
  rw [gf_pow_id hN]

/-- `(a/B + 1) B³ = (a + B) B²` for `B ≠ 0`. -/
lemma gf_div_id (a B : ℝ) (hB : B ≠ 0) : (a / B + 1) * B ^ 3 = (a + B) * B ^ 2 := by
  have h : a / B * B = a := div_mul_cancel₀ a hB
  calc (a / B + 1) * B ^ 3 = (a / B * B + B) * B ^ 2 := by ring
    _ = (a + B) * B ^ 2 := by rw [h]

/-- The middle width is at most `sc ehe`. -/
lemma gf_midWidth_le_he (N : ℕ) (U : ℝ) : midWidth N U ≤ sc ehe N :=
  min_le_left _ _

/-- The middle width is at most `c₁ + c₂ / min(U^{3/2}, 1)`. -/
lemma gf_midWidth_le_two {N : ℕ} (U : ℝ) :
    midWidth N U ≤ sc (eB aStar) N + sc (eb + aStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1 := by
  unfold midWidth
  rw [min_comm 1 (U ^ (3 / 2 : ℝ))]
  exact min_le_right _ _

/-- The middle width is positive. -/
lemma gf_midWidth_pos {N : ℕ} (hN : 1 ≤ N) {U : ℝ} (hU : 0 < U) : 0 < midWidth N U := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU _) zero_lt_one
  have hc₁ : 0 < sc (eB aStar) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hc₂ : 0 ≤ sc (eb + aStar / 2 * eP) N := by unfold sc; exact (Real.rpow_pos_of_pos hN0 _).le
  unfold midWidth
  rw [min_comm 1 (U ^ (3 / 2 : ℝ))]
  apply lt_min
  · unfold sc; exact Real.rpow_pos_of_pos hN0 _
  · exact add_pos_of_pos_of_nonneg hc₁ (div_nonneg hc₂ hm.le)

/-- Algebra of the squares: `B² t³ ≤ 2·10⁸ (c₁² R³ + c₂²)` when `B ≤ 10⁴ (c₁ + c₂/m)` and `t³ ≤ m²`. -/
lemma gf_sq_cube_bound {c₁ c₂ m B t R : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hm : 0 < m)
    (hB0 : 0 ≤ B) (hB : B ≤ 10000 * (c₁ + c₂ / m)) (ht0 : 0 ≤ t) (htR : t ≤ R)
    (htm : t ^ 3 ≤ m ^ 2) : B ^ 2 * t ^ 3 ≤ 2 * 10 ^ 8 * (c₁ ^ 2 * R ^ 3 + c₂ ^ 2) := by
  have hd0 : 0 ≤ c₂ / m := div_nonneg hc₂ hm.le
  have hdm : c₂ / m * m = c₂ := div_mul_cancel₀ c₂ hm.ne'
  have hB2 : B ^ 2 ≤ (10000 * (c₁ + c₂ / m)) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have hsq : (c₁ + c₂ / m) ^ 2 ≤ 2 * (c₁ ^ 2 + (c₂ / m) ^ 2) := by
    nlinarith [sq_nonneg (c₁ - c₂ / m)]
  have hd2 : (c₂ / m) ^ 2 * t ^ 3 ≤ c₂ ^ 2 := by
    have h1 : (c₂ / m) ^ 2 * t ^ 3 ≤ (c₂ / m) ^ 2 * m ^ 2 :=
      mul_le_mul_of_nonneg_left htm (sq_nonneg _)
    have h2 : (c₂ / m) ^ 2 * m ^ 2 = c₂ ^ 2 := by
      calc (c₂ / m) ^ 2 * m ^ 2 = (c₂ / m * m) ^ 2 := by ring
        _ = c₂ ^ 2 := by rw [hdm]
    linarith
  have ht3 : t ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ ht0 htR 3
  have h1 : c₁ ^ 2 * t ^ 3 ≤ c₁ ^ 2 * R ^ 3 := mul_le_mul_of_nonneg_left ht3 (sq_nonneg _)
  calc B ^ 2 * t ^ 3 ≤ (10000 * (c₁ + c₂ / m)) ^ 2 * t ^ 3 :=
        mul_le_mul_of_nonneg_right hB2 (by positivity)
    _ = 10 ^ 8 * (c₁ + c₂ / m) ^ 2 * t ^ 3 := by ring
    _ ≤ 10 ^ 8 * (2 * (c₁ ^ 2 + (c₂ / m) ^ 2)) * t ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    _ = 2 * 10 ^ 8 * (c₁ ^ 2 * t ^ 3 + (c₂ / m) ^ 2 * t ^ 3) := by ring
    _ ≤ 2 * 10 ^ 8 * (c₁ ^ 2 * R ^ 3 + c₂ ^ 2) := by linarith

/-- The exponent comparison of the middle mass: `1+ehe+2 eB aStar ≤ 1+eh0+2 eB lStar`. -/
lemma gf_exp_mid_mass : 1 + ehe + 2 * eB aStar ≤ 1 + eh0 + 2 * eB lStar := by
  have hP : 0 ≤ eP := by unfold eP eta; norm_num
  simp only [ehe, eB, aStar, lStar]
  linarith

/-- The mass of a middle test of width `10⁴ midWidth N U`: exponent `1 + eh0 + 2 eB lStar`. -/
lemma gf_mq_mid {N : ℕ} (hN : 1 ≤ N) (z : Phase) (u₁ l U : ℝ) (hU : 0 < U) (hl : 0 ≤ l)
    (hlU : l * U ≤ sc ehe N) :
    (N : ℝ) * gt_mq ⟨z, u₁, l, 10000 * midWidth N U, U⟩ ≤
      10 ^ 13 * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP : 0 ≤ eP := by unfold eP eta; norm_num
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU _) zero_lt_one
  have hm1 : min (U ^ (3 / 2 : ℝ)) 1 ≤ 1 := min_le_right _ _
  have hc₁ : 0 < sc (eB aStar) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hc₂ : 0 ≤ sc (eb + aStar / 2 * eP) N := by unfold sc; exact (Real.rpow_pos_of_pos hN0 _).le
  have hc21 : sc (eb + aStar / 2 * eP) N ≤ sc (eB aStar) N := by
    unfold sc
    apply gf_pow_mono hN
    simp only [eB, aStar]
    linarith
  have hBpos : 0 < 10000 * midWidth N U := mul_pos (by norm_num) (gf_midWidth_pos hN hU)
  have hBH : 10000 * midWidth N U ≤ 10000 * sc ehe N :=
    mul_le_mul_of_nonneg_left (gf_midWidth_le_he N U) (by norm_num)
  have hmid := gf_midWidth_le_two (N := N) U
  have hBm : 10000 * midWidth N U * min (U ^ (3 / 2 : ℝ)) 1 ≤ 2 * 10000 * sc (eB aStar) N := by
    have h1 : midWidth N U * min (U ^ (3 / 2 : ℝ)) 1 ≤
        (sc (eB aStar) N + sc (eb + aStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1) *
          min (U ^ (3 / 2 : ℝ)) 1 := mul_le_mul_of_nonneg_right hmid hm.le
    have h2 : (sc (eB aStar) N + sc (eb + aStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1) *
        min (U ^ (3 / 2 : ℝ)) 1 = sc (eB aStar) N * min (U ^ (3 / 2 : ℝ)) 1 +
          sc (eb + aStar / 2 * eP) N := by
      field_simp
    have h3 : sc (eB aStar) N * min (U ^ (3 / 2 : ℝ)) 1 ≤ sc (eB aStar) N :=
      mul_le_of_le_one_right hc₁.le hm1
    nlinarith
  have hsehe : 0 < sc ehe N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hw := gt_mq_width (l := l) (U := U) (B := 10000 * midWidth N U) (H1 := sc ehe N)
    (H2 := 10000 * sc ehe N) (bb := 2 * 10000 * sc (eB aStar) N) hU hl hBpos.le hlU hBH
    hsehe.le (by linarith) hBm
  have hmq : gt_mq ⟨z, u₁, l, 10000 * midWidth N U, U⟩ =
      (10000 * midWidth N U) ^ 2 * (l * U + 10000 * midWidth N U) * (min 1 U) ^ 3 :=
    gt_mq_eq ⟨z, u₁, l, 10000 * midWidth N U, U⟩ hBpos.ne'
  rw [hmq]
  calc (N : ℝ) * ((10000 * midWidth N U) ^ 2 * (l * U + 10000 * midWidth N U) * (min 1 U) ^ 3)
      ≤ (N : ℝ) * ((sc ehe N + 10000 * sc ehe N) * (2 * 10000 * sc (eB aStar) N) ^ 2) :=
        mul_le_mul_of_nonneg_left hw hN0.le
    _ = (10001 * 4 * 10 ^ 8) * ((N : ℝ) * sc ehe N * (sc (eB aStar) N) ^ 2) := by ring
    _ = (10001 * 4 * 10 ^ 8) * (N : ℝ) ^ (1 + ehe + 2 * eB aStar) := by rw [gf_pow3 hN]
    _ ≤ (10001 * 4 * 10 ^ 8) * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) :=
        mul_le_mul_of_nonneg_left (gf_pow_mono hN gf_exp_mid_mass) (by norm_num)
    _ ≤ 10 ^ 13 * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hN0.le _)

/-- The exponent of the middle velocity bound, first term: `1+ehe+2 eB aStar+3 eU ≤ 1+eh0+2 eb`. -/
lemma gf_exp_mid_vel₁ : 1 + ehe + 2 * eB aStar + 3 * eU ≤ 1 + eh0 + 2 * eb := by
  simp only [ehe, eB, eh0, eb, eU, eP, aStar, eta]
  norm_num

/-- The exponent of the middle velocity bound, second term: `1+ehe+2(eb+aStar/2 eP) = 1+eh0+2eb`. -/
lemma gf_exp_mid_vel₂ : 1 + ehe + 2 * (eb + aStar / 2 * eP) = 1 + eh0 + 2 * eb := by
  simp only [ehe]
  ring

/-- The velocity mass of a middle test: exponent `1 + eh0 + 2 eb`, with `R ≤ c · sc eU N`. -/
lemma gf_vel_mid {N : ℕ} (hN : 1 ≤ N) (l U R c : ℝ) (hU : 0 < U) (hl : 0 ≤ l)
    (hlU : l * U ≤ sc ehe N) (hR : 0 ≤ R) (hc : 1 ≤ c) (hRc : R ≤ c * sc eU N) :
    (N : ℝ) * ((l * U / (10000 * midWidth N U) + 1) * (10000 * midWidth N U) ^ 3 *
      (min (min 1 U) R) ^ 3) ≤ 10 ^ 13 * (1 + c ^ 3) * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc0 : 0 ≤ c := by linarith
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU _) zero_lt_one
  have hc₁ : 0 < sc (eB aStar) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hc₂ : 0 ≤ sc (eb + aStar / 2 * eP) N := by unfold sc; exact (Real.rpow_pos_of_pos hN0 _).le
  have hBpos : 0 < 10000 * midWidth N U := mul_pos (by norm_num) (gf_midWidth_pos hN hU)
  have hB : 10000 * midWidth N U ≤ 10000 * (sc (eB aStar) N + sc (eb + aStar / 2 * eP) N /
      min (U ^ (3 / 2 : ℝ)) 1) := mul_le_mul_of_nonneg_left (gf_midWidth_le_two U) (by norm_num)
  have hBH : 10000 * midWidth N U ≤ 10000 * sc ehe N :=
    mul_le_mul_of_nonneg_left (gf_midWidth_le_he N U) (by norm_num)
  have hBne : 10000 * midWidth N U ≠ 0 := hBpos.ne'
  have hid := gf_div_id (l * U) (10000 * midWidth N U) hBne
  have ht0 : 0 ≤ min (min 1 U) R := le_min (le_min zero_le_one hU.le) hR
  have htR : min (min 1 U) R ≤ R := min_le_right _ _
  have htm : (min (min 1 U) R) ^ 3 ≤ (min (U ^ (3 / 2 : ℝ)) 1) ^ 2 := by
    calc (min (min 1 U) R) ^ 3 ≤ (min 1 U) ^ 3 :=
          pow_le_pow_left₀ ht0 (min_le_left _ _) 3
      _ = (min (U ^ (3 / 2 : ℝ)) 1) ^ 2 := gt_min_cube hU
  have hsq := gf_sq_cube_bound (c₁ := sc (eB aStar) N) (c₂ := sc (eb + aStar / 2 * eP) N)
    (m := min (U ^ (3 / 2 : ℝ)) 1) (B := 10000 * midWidth N U) (t := min (min 1 U) R) (R := R)
    hc₁.le hc₂ hm hBpos.le hB ht0 htR htm
  have hlB : l * U + 10000 * midWidth N U ≤ 10001 * sc ehe N := by
    have := gf_midWidth_le_he N U
    linarith
  have hR3 : R ^ 3 ≤ c ^ 3 * (sc eU N) ^ 3 := by
    calc R ^ 3 ≤ (c * sc eU N) ^ 3 := pow_le_pow_left₀ hR hRc 3
      _ = c ^ 3 * (sc eU N) ^ 3 := by ring
  have T1 : (N : ℝ) * sc ehe N * (sc (eB aStar) N) ^ 2 * R ^ 3 ≤
      c ^ 3 * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
    calc (N : ℝ) * sc ehe N * (sc (eB aStar) N) ^ 2 * R ^ 3
        ≤ (N : ℝ) * sc ehe N * (sc (eB aStar) N) ^ 2 * (c ^ 3 * (sc eU N) ^ 3) :=
          mul_le_mul_of_nonneg_left hR3 (by unfold sc; positivity)
      _ = c ^ 3 * ((N : ℝ) * sc ehe N * (sc (eB aStar) N) ^ 2 * (sc eU N) ^ 3) := by ring
      _ = c ^ 3 * (N : ℝ) ^ (1 + ehe + 2 * eB aStar + 3 * eU) := by
          rw [gf_pow5 hN]
      _ ≤ c ^ 3 * (N : ℝ) ^ (1 + eh0 + 2 * eb) :=
          mul_le_mul_of_nonneg_left (gf_pow_mono hN gf_exp_mid_vel₁) (by positivity)
  have T2 : (N : ℝ) * sc ehe N * (sc (eb + aStar / 2 * eP) N) ^ 2 = (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
    rw [gf_pow3 hN, gf_exp_mid_vel₂]
  have hmain : (N : ℝ) * ((l * U / (10000 * midWidth N U) + 1) * (10000 * midWidth N U) ^ 3 *
      (min (min 1 U) R) ^ 3) ≤
      (N : ℝ) * ((10001 * sc ehe N) * (2 * 10 ^ 8 * ((sc (eB aStar) N) ^ 2 * R ^ 3 +
        (sc (eb + aStar / 2 * eP) N) ^ 2))) := by
    rw [hid]
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    calc (l * U + 10000 * midWidth N U) * (10000 * midWidth N U) ^ 2 * (min (min 1 U) R) ^ 3
        = (l * U + 10000 * midWidth N U) * ((10000 * midWidth N U) ^ 2 * (min (min 1 U) R) ^ 3) := by
          ring
      _ ≤ (10001 * sc ehe N) * (2 * 10 ^ 8 * ((sc (eB aStar) N) ^ 2 * R ^ 3 +
          (sc (eb + aStar / 2 * eP) N) ^ 2)) :=
          mul_le_mul hlB hsq (mul_nonneg (sq_nonneg _) (pow_nonneg ht0 3))
            (by unfold sc; positivity)
  calc (N : ℝ) * ((l * U / (10000 * midWidth N U) + 1) * (10000 * midWidth N U) ^ 3 *
      (min (min 1 U) R) ^ 3)
      ≤ (N : ℝ) * ((10001 * sc ehe N) * (2 * 10 ^ 8 * ((sc (eB aStar) N) ^ 2 * R ^ 3 +
        (sc (eb + aStar / 2 * eP) N) ^ 2))) := hmain
    _ = 2 * 10 ^ 8 * 10001 * ((N : ℝ) * sc ehe N * (sc (eB aStar) N) ^ 2 * R ^ 3 +
        (N : ℝ) * sc ehe N * (sc (eb + aStar / 2 * eP) N) ^ 2) := by ring
    _ ≤ 2 * 10 ^ 8 * 10001 * (c ^ 3 * (N : ℝ) ^ (1 + eh0 + 2 * eb) +
        (N : ℝ) ^ (1 + eh0 + 2 * eb)) :=
          mul_le_mul_of_nonneg_left (by linarith [T1, T2]) (by norm_num)
    _ ≤ 10 ^ 13 * (1 + c ^ 3) * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
          have hpos : 0 ≤ (N : ℝ) ^ (1 + eh0 + 2 * eb) := Real.rpow_nonneg hN0.le _
          have hY : 0 ≤ (1 + c ^ 3) * (N : ℝ) ^ (1 + eh0 + 2 * eb) :=
            mul_nonneg (by positivity) hpos
          nlinarith [hY]

end ChaosF.Proofs
