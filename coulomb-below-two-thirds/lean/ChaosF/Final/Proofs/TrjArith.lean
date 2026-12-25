module

public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `trj_small`: real arithmetic of the step and sum bounds (brief item (3)(c)-(d); prefix `trj_`)

* `trj_step_arith`: the per-step bound of `trj_step_real`, with the polylogarithmic factors
  `Λ ≤ K₀ W` (`W = L^{M}`), in the form `c₁ N²hr² + K W² p q` (`p q = p₊ p`).
* `trj_sum_final`: `≤ (c₁ + 1)(2T+1) N² r²` for the sum over the `n ≤ 2T/h + 1` inner steps,
  using the numerics `K W² p (p₊/h) ≤ N² ε² ≤ N² r²`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

theorem trj_step_arith (p q Λl Λc W K0 M Cv CR U : ℝ) (hp1 : 1 ≤ p) (hpq : p ≤ q) (hW : 1 ≤ W)
    (hK0 : 1 ≤ K0) (hΛl : 0 ≤ Λl) (hΛl' : Λl ≤ K0 * W) (hΛc : 0 ≤ Λc) (hΛc' : Λc ≤ K0 * W)
    (hM : 0 ≤ M) (hCv : 0 ≤ Cv) (hCR : 0 ≤ CR) (hU : 0 ≤ U) :
    2 * M * (Cv * (4 * U + p)) + 2 * (CR * p) * (Λl * (p + Λc * q)) + (Λc * p) ^ 2 +
        M * (Λl * (p + Λc * q)) ≤
      8 * M * Cv * U + (2 * M * Cv + 4 * CR * K0 ^ 2 + K0 ^ 2 + 2 * M * K0 ^ 2) * W ^ 2 * (p * q) := by
  have hq1 : 1 ≤ q := le_trans hp1 hpq
  have hq0 : 0 ≤ q := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hKW : 1 ≤ K0 * W := by nlinarith
  have hKW0 : 0 ≤ K0 * W := by linarith
  have hqKW : q ≤ K0 * W * q := by nlinarith
  have hBq : Λc * q ≤ K0 * W * q := mul_le_mul_of_nonneg_right hΛc' hq0
  have hpBq : p + Λc * q ≤ 2 * (K0 * W) * q := by nlinarith
  have hpq1 : p ≤ p * q := by nlinarith
  have hqpq : q ≤ p * q := by nlinarith
  have hpp : p ^ 2 ≤ p * q := by nlinarith
  have hPQ : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hW2 : 1 ≤ W ^ 2 := by nlinarith
  have hT1 : 2 * M * (Cv * (4 * U + p)) ≤ 8 * M * Cv * U + 2 * M * Cv * W ^ 2 * (p * q) := by
    have h1 : p ≤ W ^ 2 * (p * q) := by nlinarith
    have h2 : 0 ≤ 2 * M * Cv := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hA : Λl * (p + Λc * q) ≤ (K0 * W) * (2 * (K0 * W) * q) :=
    mul_le_mul hΛl' hpBq (by linarith [mul_nonneg hΛc hq0]) hKW0
  have hT2 : 2 * (CR * p) * (Λl * (p + Λc * q)) ≤ 4 * CR * K0 ^ 2 * W ^ 2 * (p * q) := by
    have h2 : 0 ≤ 2 * (CR * p) := by positivity
    have := mul_le_mul_of_nonneg_left hA h2
    nlinarith [this]
  have hT3 : (Λc * p) ^ 2 ≤ K0 ^ 2 * W ^ 2 * (p * q) := by
    have hc : Λc * p ≤ K0 * W * p := mul_le_mul_of_nonneg_right hΛc' hp0
    have h1 : (Λc * p) ^ 2 ≤ (K0 * W * p) ^ 2 := pow_le_pow_left₀ (mul_nonneg hΛc hp0) hc 2
    have h2 : (K0 * W * p) ^ 2 = K0 ^ 2 * W ^ 2 * p ^ 2 := by ring
    have h3 : K0 ^ 2 * W ^ 2 * p ^ 2 ≤ K0 ^ 2 * W ^ 2 * (p * q) :=
      mul_le_mul_of_nonneg_left hpp (by positivity)
    linarith
  have hT4 : M * (Λl * (p + Λc * q)) ≤ 2 * M * K0 ^ 2 * W ^ 2 * (p * q) := by
    have h1 : M * (Λl * (p + Λc * q)) ≤ M * ((K0 * W) * (2 * (K0 * W) * q)) :=
      mul_le_mul_of_nonneg_left hA hM
    have h2 : M * ((K0 * W) * (2 * (K0 * W) * q)) = 2 * M * K0 ^ 2 * W ^ 2 * q := by ring
    have h3 : 2 * M * K0 ^ 2 * W ^ 2 * q ≤ 2 * M * K0 ^ 2 * W ^ 2 * (p * q) :=
      mul_le_mul_of_nonneg_left hqpq (by positivity)
    linarith
  nlinarith [hT1, hT2, hT3, hT4]

theorem trj_sum_final (n T h N2 r e c1 K p q : ℝ) (hn : n ≤ 2 * T / h + 1) (hn0 : 0 ≤ n) (hT : 0 ≤ T)
    (hh : 0 < h) (hh1 : h ≤ 1) (hN2 : 0 ≤ N2) (hr : 0 ≤ r) (he : e ≤ r) (he0 : 0 ≤ e) (hc1 : 0 ≤ c1)
    (hK : 0 ≤ K) (hp : 0 ≤ p) (hq : 0 ≤ q) (hnum : K * (p * (q / h)) ≤ N2 * e ^ 2) :
    n * (c1 * (N2 * h * r ^ 2) + K * (p * q)) ≤ (c1 + 1) * (2 * T + 1) * N2 * r ^ 2 := by
  have hh0 : h ≠ 0 := hh.ne'
  have hr2 : e ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ he0 he 2
  have hA : n * (c1 * (N2 * h * r ^ 2)) ≤ (2 * T / h + 1) * (c1 * (N2 * h * r ^ 2)) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have hA2 : (2 * T / h + 1) * (c1 * (N2 * h * r ^ 2)) = c1 * N2 * r ^ 2 * (2 * T + h) := by
    field_simp
  have hA3 : c1 * N2 * r ^ 2 * (2 * T + h) ≤ c1 * N2 * r ^ 2 * (2 * T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : n * (K * (p * q)) ≤ (2 * T / h + 1) * (K * (p * q)) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have hB2 : (2 * T / h + 1) * (K * (p * q)) = (2 * T + h) * (K * (p * (q / h))) := by
    field_simp
  have hK' : 0 ≤ K * (p * (q / h)) := by positivity
  have hB3 : (2 * T + h) * (K * (p * (q / h))) ≤ (2 * T + 1) * (K * (p * (q / h))) :=
    mul_le_mul_of_nonneg_right (by linarith) hK'
  have hB4 : (2 * T + 1) * (K * (p * (q / h))) ≤ (2 * T + 1) * (N2 * e ^ 2) :=
    mul_le_mul_of_nonneg_left hnum (by linarith)
  have hB5 : (2 * T + 1) * (N2 * e ^ 2) ≤ (2 * T + 1) * (N2 * r ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 hN2) (by linarith)
  have hsplit : n * (c1 * (N2 * h * r ^ 2) + K * (p * q)) =
      n * (c1 * (N2 * h * r ^ 2)) + n * (K * (p * q)) := by ring
  have hrhs : (c1 + 1) * (2 * T + 1) * N2 * r ^ 2 =
      c1 * N2 * r ^ 2 * (2 * T + 1) + (2 * T + 1) * (N2 * r ^ 2) := by ring
  rw [hsplit, hrhs]
  linarith

end ChaosF.Proofs
