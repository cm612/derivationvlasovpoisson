module

public import ChaosF.Section3.Proofs.GtOmitF2

/-! # Masses of the omitted tests (`GtOmitF3`), part one: powers, tubes and balls

The tests of the omitted classes have masses `N · gt_mq g ≤ C · N^{e}` with the exponents of the
plan: a tube of width `10⁴ tubeWidth(N^y)` has exponent `1 + eh0 + 2y`, a ball of radius `20 N^y`
(velocity `N²`) has exponent `1 + 3y`. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- `N^{1+x+2y} = N · N^x · (N^y)²`. -/
lemma gf_pow_id {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    (N : ℝ) ^ (1 + x + 2 * y) = (N : ℝ) * (N : ℝ) ^ x * ((N : ℝ) ^ y) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one, gt_rpow_sq _ hN0 y]

/-- Powers of `N` are monotone in the exponent. -/
lemma gf_pow_mono {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- The box conditions of a tube test `⟨z, u₁, u₂ - u₁, B, U⟩`. -/
lemma gf_box_tube {N : ℕ} (hN : 1 ≤ N) (z : Phase) (u₁ u₂ B U : ℝ) (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 3 * sc eH N) (hB : 0 < B) (hBU : B ≤ U)
    (hB8 : 1 / (N : ℝ) ^ 8 ≤ B) (hU5 : U ≤ (N : ℝ) ^ 5) : GtBox N ⟨z, u₁, u₂ - u₁, B, U⟩ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN8 : (N : ℝ) ^ 7 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN58 : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  refine ⟨?_, ?_, ⟨hu₁, by linarith, ?_, hB, hBU⟩, hB8, hU5.trans hN58⟩
  · show ‖z.1‖ ≤ (N : ℝ) ^ 8
    linarith [norm_nonneg z.1, norm_nonneg z.2]
  · show ‖z.2‖ ≤ (N : ℝ) ^ 8
    linarith [norm_nonneg z.1, norm_nonneg z.2]
  · show u₁ + (u₂ - u₁) ≤ 3 * sc eH N
    linarith

/-- The mass of a tube test of width `10⁴ tubeWidth(N^y)`: exponent `1 + eh0 + 2y`. -/
lemma gf_mq_tube {N : ℕ} (hN : 1 ≤ N) (y : ℝ) (z : Phase) (u₁ l U : ℝ) (hU : 0 < U) (hl : 0 ≤ l)
    (hlU : l * U ≤ sc eh0 N) :
    (N : ℝ) * gt_mq ⟨z, u₁, l, 10000 * tubeWidth N (sc y N) U, U⟩ ≤
      10 ^ 13 * (N : ℝ) ^ (1 + eh0 + 2 * y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsx : 0 < sc eh0 N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hsy : 0 < sc y N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU _) zero_lt_one
  unfold tubeWidth
  set B := 10000 * min (sc eh0 N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) with hBdef
  have hB0 : 0 < B := by
    rw [hBdef]; exact mul_pos (by norm_num) (lt_min hsx (div_pos hsy hm))
  have hBH : B ≤ 10000 * sc eh0 N := by
    rw [hBdef]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hBm : B * min (U ^ (3 / 2 : ℝ)) 1 ≤ 10000 * sc y N := by
    rw [hBdef]
    have := gt_width_mul (U := U) (b := sc y N) hU (sc eh0 N)
    nlinarith [this]
  have hmq : gt_mq ⟨z, u₁, l, B, U⟩ = B ^ 2 * (l * U + B) * (min 1 U) ^ 3 :=
    gt_mq_eq ⟨z, u₁, l, B, U⟩ hB0.ne'
  have hw := gt_mq_width (l := l) (U := U) (B := B) (H1 := sc eh0 N) (H2 := 10000 * sc eh0 N)
    (bb := 10000 * sc y N) hU hl hB0.le hlU hBH hsx.le (by positivity) hBm
  have hid : (N : ℝ) * ((sc eh0 N + 10000 * sc eh0 N) * (10000 * sc y N) ^ 2) =
      10 ^ 8 * 10001 * (N : ℝ) ^ (1 + eh0 + 2 * y) := by
    rw [gf_pow_id hN]; unfold sc; ring
  have hpos : 0 ≤ (N : ℝ) ^ (1 + eh0 + 2 * y) := Real.rpow_nonneg hN0.le _
  rw [hmq]
  calc (N : ℝ) * (B ^ 2 * (l * U + B) * (min 1 U) ^ 3)
      ≤ (N : ℝ) * ((sc eh0 N + 10000 * sc eh0 N) * (10000 * sc y N) ^ 2) :=
        mul_le_mul_of_nonneg_left hw hN0.le
    _ = 10 ^ 8 * 10001 * (N : ℝ) ^ (1 + eh0 + 2 * y) := hid
    _ ≤ 10 ^ 13 * (N : ℝ) ^ (1 + eh0 + 2 * y) := by nlinarith

/-- The mass of a ball test `⟨z, u, 0, 2 · 20 N^y, N²⟩`: exponent `1 + 3y`. -/
lemma gf_mq_ball {N : ℕ} (hN : 1 ≤ N) (z : Phase) (u y : ℝ) :
    (N : ℝ) * gt_mq ⟨z, u, 0, 2 * (20 * sc y N), (N : ℝ) ^ 2⟩ ≤ 64000 * (N : ℝ) ^ (1 + 3 * y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmin : min (1 : ℝ) ((N : ℝ) ^ 2) = 1 := min_eq_left (one_le_pow₀ hN1)
  have key : gt_mq ⟨z, u, 0, 2 * (20 * sc y N), (N : ℝ) ^ 2⟩ = (2 * (20 * sc y N)) ^ 3 := by
    unfold gt_mq
    simp only [zero_mul, zero_div, zero_add, one_mul, hmin, one_pow, mul_one]
  have hc : (sc y N) ^ 3 = (N : ℝ) ^ (3 * y) := by
    unfold sc; exact gt_rpow_cube _ hN0 y
  have h3 : (2 * (20 * sc y N)) ^ 3 = 64000 * (N : ℝ) ^ (3 * y) := by
    rw [show (2 * (20 * sc y N)) ^ 3 = 64000 * (sc y N) ^ 3 by ring, hc]
  rw [key, h3, Real.rpow_add hN0, Real.rpow_one]
  exact le_of_eq (by ring)

/-- The velocity mass of a ball test: the velocity factor is at most one. -/
lemma gf_vel_ball {N : ℕ} (hN : 1 ≤ N) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (N : ℝ) * ((0 * (N : ℝ) ^ 2 / B + 1) * B ^ 3 * (min (min 1 ((N : ℝ) ^ 2)) R) ^ 3) ≤
      (N : ℝ) * B ^ 3 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : min (min 1 ((N : ℝ) ^ 2)) R ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h0 : 0 ≤ min (min 1 ((N : ℝ) ^ 2)) R :=
    le_min (le_min zero_le_one (by positivity)) hR
  have h3 : (min (min 1 ((N : ℝ) ^ 2)) R) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have e1 : (0 * (N : ℝ) ^ 2 / B + 1) = 1 := by rw [zero_mul, zero_div, zero_add]
  rw [e1, one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h3) hN0

end ChaosF.Proofs
