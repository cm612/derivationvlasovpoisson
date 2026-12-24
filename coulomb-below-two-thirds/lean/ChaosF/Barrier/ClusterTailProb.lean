module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B5 (cluster tail): the exponential bound of the probability step.

`ct_exp_bound`: the target `exp(-(C(1+μ(log N+|log ε|)+N²R³)))` lies below the lower bound
`(c(δε)³)^{2k} · ½ exp(-2N C₂(Rh³+NR³+e'))` of `cluster_event_probability`, once `N Rh³ = 1`, `N e' ≤ 1`,
`log N ≥ 1` and `2k ≤ 4Bμ`.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal

/-- The constant `C` of `ct_exp_bound`. -/
noncomputable def ct_const (B c δ C₂ : ℝ) : ℝ :=
  4 * B * (|Real.log c| + 3 * |Real.log δ|) + 12 * B + 6 * C₂ + 1

/-- The logarithm of the probability lower bound, written as an exponential of a linear expression. -/
lemma ct_rhs_eq_exp (a Y : ℝ) (k : ℕ) (ha : 0 < a) :
    a ^ (2 * k) * (1 / 2 * Real.exp (-Y)) = Real.exp (2 * k * Real.log a + (-Real.log 2) + (-Y)) := by
  have h1 : a ^ (2 * k) = Real.exp (2 * k * Real.log a) := by
    conv_lhs => rw [← Real.exp_log (pow_pos ha (2 * k))]
    rw [Real.log_pow]
    congr 1
    push_cast
    ring
  have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The exponential lower bound of the probability step (`N` large, see the module comment). -/
theorem ct_exp_bound (B μ C₂ c δ ε Rh R e' : ℝ) (N k : ℕ) (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε)
    (hB : 0 ≤ B) (hμ : 1 ≤ μ) (hk : (k : ℝ) ≤ 2 * B * μ) (hC₂ : 0 ≤ C₂) (hL : 1 ≤ Real.log N)
    (hNRh : (N : ℝ) * Rh ^ 3 = 1) (hNe' : (N : ℝ) * e' ≤ 1) (hR : 0 ≤ R) :
    Real.exp (-(ct_const B c δ C₂ * (1 + μ * (Real.log N + |Real.log ε|) + (N : ℝ) ^ 2 * R ^ 3))) ≤
      (c * (δ * ε) ^ 3) ^ (2 * k) * (1 / 2 * Real.exp (-(2 * N * (C₂ * (Rh ^ 3 + N * R ^ 3 + e'))))) := by
  have ha : 0 < c * (δ * ε) ^ 3 := mul_pos hc (pow_pos (mul_pos hδ hε) 3)
  have hK0 : 0 ≤ (N : ℝ) ^ 2 * R ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg hR 3)
  have hμ0 : 0 ≤ μ := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP1n : 0 ≤ |Real.log c| + 3 * |Real.log δ| := by positivity
  have hQ1n : 0 ≤ |Real.log ε| := abs_nonneg _
  have hlogA : Real.log (c * (δ * ε) ^ 3) = Real.log c + 3 * (Real.log δ + Real.log ε) := by
    rw [Real.log_mul hc.ne' (pow_pos (mul_pos hδ hε) 3).ne', Real.log_pow,
      Real.log_mul hδ.ne' hε.ne']
    push_cast
    ring
  have hA1 : -((|Real.log c| + 3 * |Real.log δ|) + 3 * |Real.log ε|) ≤ Real.log (c * (δ * ε) ^ 3) := by
    rw [hlogA]
    linarith [neg_abs_le (Real.log c), neg_abs_le (Real.log δ), neg_abs_le (Real.log ε)]
  have hA2 : 2 * (k : ℝ) * (-((|Real.log c| + 3 * |Real.log δ|) + 3 * |Real.log ε|)) ≤
      2 * k * Real.log (c * (δ * ε) ^ 3) :=
    mul_le_mul_of_nonneg_left hA1 (by positivity)
  have hA3 : 2 * (k : ℝ) * ((|Real.log c| + 3 * |Real.log δ|) + 3 * |Real.log ε|) ≤
      4 * B * μ * ((|Real.log c| + 3 * |Real.log δ|) + 3 * |Real.log ε|) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [abs_nonneg (Real.log ε)])
  have hY : 2 * (N : ℝ) * (C₂ * (Rh ^ 3 + N * R ^ 3 + e')) ≤
      4 * C₂ + 2 * C₂ * ((N : ℝ) ^ 2 * R ^ 3) := by
    have e1 : 2 * (N : ℝ) * (C₂ * (Rh ^ 3 + N * R ^ 3 + e')) =
        2 * C₂ * ((N : ℝ) * Rh ^ 3) + 2 * C₂ * ((N : ℝ) ^ 2 * R ^ 3) + 2 * C₂ * ((N : ℝ) * e') := by
      ring
    rw [e1, hNRh]
    have := mul_le_mul_of_nonneg_left hNe' hC₂
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_two_lt_d9]
  have hCdef : ct_const B c δ C₂ = 4 * B * (|Real.log c| + 3 * |Real.log δ|) + 12 * B + 6 * C₂ + 1 := rfl
  have hBP : 0 ≤ B * (|Real.log c| + 3 * |Real.log δ|) := mul_nonneg hB hP1n
  have hC0 : 0 ≤ ct_const B c δ C₂ := by rw [hCdef]; linarith
  have hCP : 4 * B * (|Real.log c| + 3 * |Real.log δ|) ≤ ct_const B c δ C₂ := by
    rw [hCdef]; linarith
  have hC12 : 12 * B ≤ ct_const B c δ C₂ := by
    rw [hCdef]; linarith
  have hC2 : 2 * C₂ ≤ ct_const B c δ C₂ := by
    rw [hCdef]; linarith
  have hC4 : 4 * C₂ + 1 ≤ ct_const B c δ C₂ := by
    rw [hCdef]; linarith
  have hm1 : 4 * B * (|Real.log c| + 3 * |Real.log δ|) * μ ≤ ct_const B c δ C₂ * μ :=
    mul_le_mul_of_nonneg_right hCP hμ0
  have hm2 : 12 * B * (μ * |Real.log ε|) ≤ ct_const B c δ C₂ * (μ * |Real.log ε|) :=
    mul_le_mul_of_nonneg_right hC12 (mul_nonneg hμ0 hQ1n)
  have hm3 : 2 * C₂ * ((N : ℝ) ^ 2 * R ^ 3) ≤ ct_const B c δ C₂ * ((N : ℝ) ^ 2 * R ^ 3) :=
    mul_le_mul_of_nonneg_right hC2 hK0
  have hm4 : ct_const B c δ C₂ * μ ≤ ct_const B c δ C₂ * (μ * Real.log N) := by
    have : μ ≤ μ * Real.log N := by nlinarith [mul_nonneg hμ0 (sub_nonneg.2 hL)]
    exact mul_le_mul_of_nonneg_left this hC0
  rw [ct_rhs_eq_exp (c * (δ * ε) ^ 3) (2 * N * (C₂ * (Rh ^ 3 + N * R ^ 3 + e'))) k ha, Real.exp_le_exp]
  linarith [hA2, hA3, hY, hlog2, hm1, hm2, hm3, hm4, hC4]

end ChaosF.BarrierProofs
