module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

open Real

namespace RieszChaos.M15

/-! ## Scalar exponent arithmetic for the path-loss field estimates -/

/-- `2/p - 3/2` lies strictly in `(-1/6, 0)` on `4/3 < p < 3/2`. -/
lemma exp_mem_Ioo {p : ℝ} (hp1 : (4 : ℝ) / 3 < p) (hp2 : p < (3 : ℝ) / 2) :
    -(1 : ℝ) / 6 < 2 / p - 3 / 2 ∧ 2 / p - 3 / 2 < 0 := by
  have hp : 0 < p := by linarith
  have h1 : 2 / p < (3 : ℝ) / 2 := by
    rw [div_lt_iff₀ hp]
    nlinarith
  have h2 : (4 : ℝ) / 3 < 2 / p := by
    rw [lt_div_iff₀ hp]
    nlinarith
  constructor <;> linarith

/-- At the critical exponent `p = 3/2`, `2/p - 3/2 = -1/6`. -/
lemma exp_at_p32 : (2 : ℝ) / (3 / 2) - 3 / 2 = -(1 : ℝ) / 6 := by
  norm_num

/-- For `N ≥ 1` and `4/3 < p < 3/2`, the factor `N^(2/p - 3/2)` is at most one. -/
lemma rpow_exp_le_one {N p : ℝ} (hN : 1 ≤ N) (hp1 : (4 : ℝ) / 3 < p)
    (hp2 : p < (3 : ℝ) / 2) : N ^ (2 / p - 3 / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hN (le_of_lt (exp_mem_Ioo hp1 hp2).2)

/-- On `4/3 < p < 3/2`, the subleading exponents `1/p - 1` and `2/p - 2`
are dominated by the main exponent `2/p - 3/2`. -/
lemma subleading_exp_le_main {p : ℝ} (hp1 : (4 : ℝ) / 3 < p)
    (hp2 : p < (3 : ℝ) / 2) :
    1 / p - 1 ≤ 2 / p - 3 / 2 ∧ 2 / p - 2 ≤ 2 / p - 3 / 2 := by
  have hp : 0 < p := by linarith
  have hp2' : p < 2 := by linarith
  have hhalf : (1 : ℝ) / 2 ≤ 1 / p := by
    rw [le_div_iff₀ hp]
    nlinarith
  have htwo : 2 / p = 2 * (1 / p) := by ring
  constructor <;> linarith

/-- The pair normalisation identity `N^{-3/2} (N²)^{1/p} = N^{2/p - 3/2}`. -/
lemma pair_normalisation_rpow {N p : ℝ} (hN : 0 < N) :
    N ^ (-(3 : ℝ) / 2) * (N ^ 2) ^ (1 / p) = N ^ (2 / p - 3 / 2) := by
  have hN0 : 0 ≤ N := le_of_lt hN
  calc
    N ^ (-(3 : ℝ) / 2) * (N ^ 2) ^ (1 / p)
        = N ^ (-(3 : ℝ) / 2) * (N ^ (2 : ℝ)) ^ (1 / p) := by
          rw [Real.rpow_two]
    _ = N ^ (-(3 : ℝ) / 2) * N ^ (2 * (1 / p)) := by
          rw [Real.rpow_mul hN0]
    _ = N ^ (-(3 : ℝ) / 2 + 2 * (1 / p)) := by
          rw [Real.rpow_add hN]
    _ = N ^ (2 / p - 3 / 2) := by
          congr 1
          ring

/-- At `p = 3/2` the pair normalisation reduces exactly to `N^{-1/6}`. -/
lemma pair_normalisation_p32 {N : ℝ} (hN : 0 < N) :
    N ^ (-(3 : ℝ) / 2) * (N ^ 2) ^ (1 / ((3 : ℝ) / 2)) = N ^ (-(1 : ℝ) / 6) := by
  rw [pair_normalisation_rpow hN]
  norm_num

/-- The row-mean truncation error scale: `N^{1/2} * N^{-3} = N^{-5/2}`. -/
lemma row_error_rpow {N : ℝ} (hN : 0 < N) :
    N ^ ((1 : ℝ) / 2) * N ^ (-(3 : ℝ)) = N ^ (-(5 : ℝ) / 2) := by
  rw [← Real.rpow_add hN]
  congr 1
  norm_num

/-- For `N ≥ 2` the row-mean truncation error `N^{-5/2}` is dominated by the
critical rate `N^{-1/6} (log N)^{2/3}`. -/
lemma row_error_le_critical_rate {N : ℝ} (hN : 2 ≤ N) :
    N ^ (-(5 : ℝ) / 2) ≤ N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 < N := by linarith
  have hlog_half : (1 : ℝ) / 2 ≤ Real.log N := by
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num1 at this ⊢
      linarith
    have hmono : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    linarith
  have hlog_nonneg : 0 ≤ Real.log N := le_trans (by norm_num) hlog_half
  have hpow : N ^ (-(7 : ℝ) / 3) ≤ (Real.log N) ^ ((2 : ℝ) / 3) := by
    have hA : N ^ (-(7 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(7 : ℝ) / 3) := by
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by norm_num)
    have hB : (2 : ℝ) ^ (-(7 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num
    have hC : (2 : ℝ) ^ (-(2 : ℝ) / 3) = ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg_eq_inv_rpow]
      norm_num
    have hD : ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (Real.log N) ^ ((2 : ℝ) / 3) := by
      exact Real.rpow_le_rpow (by norm_num) hlog_half (by norm_num)
    linarith
  calc
    N ^ (-(5 : ℝ) / 2) = N ^ (-(1 : ℝ) / 6) * N ^ (-(7 : ℝ) / 3) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    _ ≤ N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) := by
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hNpos) _)

/-- The truncation cutoff `N^{-3}` has `-log` equal to `3 log N`. -/
lemma neg_log_truncation {N : ℝ} (hN : 0 < N) :
    -Real.log (N ^ (-(3 : ℝ))) = 3 * Real.log N := by
  rw [Real.log_rpow hN]
  ring

/-- The logarithmic factor with the cutoff `N^{-3}`: `(log(1/ε))^{2/3}` at
`ε = N^{-3}` is `3^{2/3} (log N)^{2/3}`. -/
lemma log_truncation_rpow {N : ℝ} (hN : 2 ≤ N) :
    (Real.log (1 / (N ^ (-(3 : ℝ))))) ^ ((2 : ℝ) / 3) =
      (3 : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hNpos : 0 < N := by linarith
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hopen : 1 / (N ^ (-(3 : ℝ))) = N ^ (3 : ℝ) := by
    rw [one_div, ← Real.rpow_neg hNpos.le]
    congr 1
    norm_num
  rw [hopen, Real.log_rpow hNpos]
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hlog_nonneg]

/-- The logarithmic factor at cutoff `N^{-3}` is bounded by a constant times
`(log N)^{2/3}` (explicit constant `3^{2/3}`). -/
lemma log_truncation_le {N : ℝ} (hN : 2 ≤ N) :
    (Real.log (1 / (N ^ (-(3 : ℝ))))) ^ ((2 : ℝ) / 3) ≤
      (4 : ℝ) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  rw [log_truncation_rpow hN]
  have h3 : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 := by
    have hle : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hle
    linarith
  have hlog_nonneg : 0 ≤ (Real.log N) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  nlinarith

/-- Uniform two-sided bound on the main scaling factor: for `N ≥ 1` and
`4/3 < p < 3/2`, `N^{-1/6} ≤ N^{2/p-3/2} ≤ 1`. -/
lemma rpow_exp_bounds {N p : ℝ} (hN : 1 ≤ N) (hp1 : (4 : ℝ) / 3 < p)
    (hp2 : p < (3 : ℝ) / 2) :
    N ^ (-(1 : ℝ) / 6) ≤ N ^ (2 / p - 3 / 2) ∧ N ^ (2 / p - 3 / 2) ≤ 1 := by
  have ex := exp_mem_Ioo hp1 hp2
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hN (le_of_lt ex.1)
  · exact Real.rpow_le_one_of_one_le_of_nonpos hN (le_of_lt ex.2)

/-- On `4/3 < p < 3/2`, the single-particle scale `N^{-1/2}` is dominated by
the main pair scale `N^{2/p-3/2}` for `N ≥ 1`. -/
lemma half_exp_le_main {p : ℝ} (hp1 : (4 : ℝ) / 3 < p) (hp2 : p < (3 : ℝ) / 2) :
    -(1 : ℝ) / 2 ≤ 2 / p - 3 / 2 := by
  have hp : 0 < p := by linarith
  have hle : (1 : ℝ) ≤ 2 / p := by
    rw [le_div_iff₀ hp]
    linarith
  linarith

lemma rpow_half_le_main {N p : ℝ} (hN : 1 ≤ N) (hp1 : (4 : ℝ) / 3 < p)
    (hp2 : p < (3 : ℝ) / 2) :
    N ^ (-(1 : ℝ) / 2) ≤ N ^ (2 / p - 3 / 2) :=
  Real.rpow_le_rpow_of_exponent_le hN (half_exp_le_main hp1 hp2)

/-- The diagonal-sum scale `N^{1/p-3/2}` is dominated by the main pair scale
`N^{2/p-3/2}` for `N ≥ 1`. -/
lemma rpow_diagonal_le_main {N p : ℝ} (hN : 1 ≤ N) (hp : 0 < p) :
    N ^ (1 / p - 3 / 2) ≤ N ^ (2 / p - 3 / 2) := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  have : 1 / p ≤ 2 / p := by
    rw [div_le_div_iff₀ hp hp]
    nlinarith
  linarith

/-- At `p = 3/2`, the single-particle scale `N^{-1/2}` is dominated by the
critical truncated rate up to the explicit constant `2`, for all `N ≥ 2`. -/
lemma rpow_half_le_critical_rate {N : ℝ} (hN : 2 ≤ N) :
    N ^ (-(1 : ℝ) / 2) ≤
      2 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hNpos : 0 < N := by linarith
  have hlog_half : (1 : ℝ) / 2 ≤ Real.log N := by
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num1 at this ⊢
      linarith
    have hmono : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    linarith
  have hlog_nonneg : 0 ≤ Real.log N := le_trans (by norm_num) hlog_half
  have hA : N ^ (-(1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hB : (1 : ℝ) ≤ 2 * (Real.log N) ^ ((2 : ℝ) / 3) := by
    have hC : ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (Real.log N) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) hlog_half (by norm_num)
    have hD : (1 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) := by
      have hE : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_one] at hE
      linarith
    nlinarith
  calc
    N ^ (-(1 : ℝ) / 2) = N ^ (-(1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    _ ≤ N ^ (-(1 : ℝ) / 6) * 1 := by
      exact mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg (le_of_lt hNpos) _)
    _ ≤ N ^ (-(1 : ℝ) / 6) * (2 * (Real.log N) ^ ((2 : ℝ) / 3)) := by
      exact mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg (le_of_lt hNpos) _)
    _ = 2 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) := by ring

/-- `p ↦ 2/p - 3/2` is nonincreasing on `(0, ∞)`. -/
lemma main_exp_antitone {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    2 / q - 3 / 2 ≤ 2 / p - 3 / 2 := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have h : 2 / q ≤ 2 / p := by
    rw [div_le_div_iff₀ hq hp]
    linarith
  linarith

/-- For `N ≥ 1`, the main factor is nonincreasing in the exponent. -/
lemma rpow_main_exp_antitone {N p q : ℝ} (hN : 1 ≤ N) (hp : 0 < p) (hpq : p ≤ q) :
    N ^ (2 / q - 3 / 2) ≤ N ^ (2 / p - 3 / 2) :=
  Real.rpow_le_rpow_of_exponent_le hN (main_exp_antitone hp hpq)

/-- Dyadic shell summation: for `s > 0`, the geometric sum
`∑_{j<J} 2^{-j s}` is bounded by `(1 - 2^{-s})⁻¹`, uniformly in `J`. -/
lemma dyadic_shell_sum_le {s : ℝ} (hs : 0 < s) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ (-s)) ≤
      (1 - (2 : ℝ) ^ (-s))⁻¹ := by
  have hsummand : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ j := by
    intro j
    rw [← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (j : ℝ) (-s)]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-s) (j : ℝ)]
    congr 1
    ring
  simp_rw [hsummand]
  have hx0 : (2 : ℝ) ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hx1 : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-s) := Real.rpow_nonneg (by norm_num) _
  have h := geom_sum_Ico_le_of_lt_one (x := (2 : ℝ) ^ (-s)) hnonneg hx1 (m := 0) (n := J)
  simpa using h

/-- At `p = 3/2`, the `O(N^{-1})` test-derivative error scale is dominated
by the critical truncated rate (with constant `1`) for all `N ≥ 2`. -/
lemma rpow_inv_le_critical_rate {N : ℝ} (hN : 2 ≤ N) :
    N ^ (-(1 : ℝ)) ≤ N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hNpos : 0 < N := by linarith
  have hlog_half : (1 : ℝ) / 2 ≤ Real.log N := by
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num1 at this ⊢
      linarith
    have hmono : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    linarith
  have hlog_nonneg : 0 ≤ Real.log N := le_trans (by norm_num) hlog_half
  have hpow_le_log : N ^ (-(5 : ℝ) / 4) ≤ Real.log N := by
    have hA : N ^ (-(5 : ℝ) / 4) ≤ (2 : ℝ) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hN (by norm_num)
    have hB : (2 : ℝ) ^ (-(5 : ℝ) / 4) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num
    have hC : (2 : ℝ) ^ (-(1 : ℝ)) = (1 : ℝ) / 2 := by
      rw [Real.rpow_neg_one]
      norm_num
    linarith
  have hpow : (N ^ (-(5 : ℝ) / 4)) ^ ((2 : ℝ) / 3) ≤
      (Real.log N) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hNpos) _) hpow_le_log (by norm_num)
  have hleft : (N ^ (-(5 : ℝ) / 4)) ^ ((2 : ℝ) / 3) = N ^ (-(5 : ℝ) / 6) := by
    rw [← Real.rpow_mul (le_of_lt hNpos)]
    congr 1
    norm_num
  have h5 : N ^ (-(5 : ℝ) / 6) ≤ (Real.log N) ^ ((2 : ℝ) / 3) := by
    simpa [hleft] using hpow
  calc
    N ^ (-(1 : ℝ)) = N ^ (-(1 : ℝ) / 6) * N ^ (-(5 : ℝ) / 6) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    _ ≤ N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (le_of_lt hNpos) _)


/-- Absorption of the three subleading error scales into the main
`N^{2/p-3/2}` estimate on `4/3 < p < 3/2`. -/
lemma absorb_untargeted_errors {N p A B0 B1 B2 B3 B4 C0 C1 C2 C3 C4 : ℝ}
    (hN : 1 ≤ N) (hp1 : (4 : ℝ) / 3 < p) (hp2 : p < (3 : ℝ) / 2)
    (hA : 0 ≤ A) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hB0 : B0 ≤ C0 * N ^ (2 / p - 3 / 2) * A)
    (hB1 : B1 ≤ C1 * N ^ (-(1 : ℝ) / 2) * A)
    (hB2 : B2 ≤ C2 * N ^ (1 / p - 1) * A)
    (hB3 : B3 ≤ C3 * N ^ (2 / p - 2) * A)
    (hB4 : B4 ≤ C4 * N ^ (-(1 : ℝ)) * A) :
    B0 + B1 + B2 + B3 + B4 ≤
      (C0 + C1 + C2 + C3 + C4) * N ^ (2 / p - 3 / 2) * A := by
  have hM0 : 0 ≤ N ^ (2 / p - 3 / 2) := Real.rpow_nonneg (by linarith) _
  have hMA : 0 ≤ N ^ (2 / p - 3 / 2) * A := mul_nonneg hM0 hA
  have hcmp1 : N ^ (-(1 : ℝ) / 2) ≤ N ^ (2 / p - 3 / 2) :=
    rpow_half_le_main hN hp1 hp2
  have hcmp2 : N ^ (1 / p - 1) ≤ N ^ (2 / p - 3 / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hN (subleading_exp_le_main hp1 hp2).1
  have hcmp3 : N ^ (2 / p - 2) ≤ N ^ (2 / p - 3 / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hN (subleading_exp_le_main hp1 hp2).2
  have step : ∀ (C X : ℝ), 0 ≤ C → X ≤ N ^ (2 / p - 3 / 2) →
      C * X * A ≤ C * N ^ (2 / p - 3 / 2) * A := by
    intro C X hC0 hX
    have h1 : X * A ≤ N ^ (2 / p - 3 / 2) * A :=
      mul_le_mul_of_nonneg_right hX hA
    calc C * X * A = C * (X * A) := by ring
      _ ≤ C * (N ^ (2 / p - 3 / 2) * A) :=
        mul_le_mul_of_nonneg_left h1 hC0
      _ = C * N ^ (2 / p - 3 / 2) * A := by ring
  have e1 : B1 ≤ C1 * N ^ (2 / p - 3 / 2) * A :=
    le_trans hB1 (step C1 (N ^ (-(1 : ℝ) / 2)) hC1 hcmp1)
  have e2 : B2 ≤ C2 * N ^ (2 / p - 3 / 2) * A :=
    le_trans hB2 (step C2 (N ^ (1 / p - 1)) hC2 hcmp2)
  have e3 : B3 ≤ C3 * N ^ (2 / p - 3 / 2) * A :=
    le_trans hB3 (step C3 (N ^ (2 / p - 2)) hC3 hcmp3)
  have hcmp4 : N ^ (-(1 : ℝ)) ≤ N ^ (2 / p - 3 / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    have := (exp_mem_Ioo hp1 hp2).1
    linarith
  have e4 : B4 ≤ C4 * N ^ (2 / p - 3 / 2) * A :=
    le_trans hB4 (step C4 (N ^ (-(1 : ℝ))) hC4 hcmp4)
  have sumC : C0 * N ^ (2 / p - 3 / 2) * A + C1 * N ^ (2 / p - 3 / 2) * A +
      C2 * N ^ (2 / p - 3 / 2) * A + C3 * N ^ (2 / p - 3 / 2) * A +
      C4 * N ^ (2 / p - 3 / 2) * A =
      (C0 + C1 + C2 + C3 + C4) * N ^ (2 / p - 3 / 2) * A := by ring
  linarith

/-- Absorption of the subleading scales into the critical truncated
`p = 3/2` rate `m^4 N^{-1/6} (log N)^{2/3}`.  The `N^{-1/2}` error costs a
factor `2`; the cutoff row error `N^{-5/2}` costs nothing. -/
lemma absorb_truncated_errors {N m A B0 B1 B2 B3 C0 C1 C2 C3 : ℝ}
    (hN : 2 ≤ N) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hB0 : B0 ≤ C0 * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A)
    (hB1 : B1 ≤ C1 * m ^ 4 * N ^ (-(1 : ℝ) / 2) * A)
    (hB2 : B2 ≤ C2 * m ^ 4 * N ^ (-(5 : ℝ) / 2) * A)
    (hB3 : B3 ≤ C3 * m ^ 4 * N ^ (-(1 : ℝ)) * A) :
    B0 + B1 + B2 + B3 ≤
      (C0 + 2 * C1 + C2 + C3) * m ^ 4 * N ^ (-(1 : ℝ) / 6) *
        (Real.log N) ^ ((2 : ℝ) / 3) * A := by
  have hNpos : 0 < N := by linarith
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hm4 : 0 ≤ m ^ 4 := pow_nonneg hm 4
  have hR0 : 0 ≤ N ^ (-(1 : ℝ) / 6) := Real.rpow_nonneg (le_of_lt hNpos) _
  have hL0 : 0 ≤ (Real.log N) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hlog_nonneg _
  have hrate0 : 0 ≤ N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) :=
    mul_nonneg hR0 hL0
  have hcmp1 : N ^ (-(1 : ℝ) / 2) ≤
      2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3)) := by
    have := rpow_half_le_critical_rate hN
    linarith [show 2 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) =
      2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3)) by ring]
  have hcmp2 : N ^ (-(5 : ℝ) / 2) ≤
      N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) :=
    row_error_le_critical_rate hN
  have step : ∀ (C X : ℝ), 0 ≤ C → X ≤ N ^ (-(1 : ℝ) / 6) *
      (Real.log N) ^ ((2 : ℝ) / 3) →
      C * m ^ 4 * X * A ≤
        C * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A := by
    intro C X hC hX
    have hX' : X * A ≤ (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3)) * A :=
      mul_le_mul_of_nonneg_right hX hA
    have hmA : 0 ≤ m ^ 4 * A := mul_nonneg hm4 hA
    have h1 : m ^ 4 * X * A ≤
        m ^ 4 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3)) * A := by
      calc m ^ 4 * X * A = m ^ 4 * (X * A) := by ring
        _ ≤ m ^ 4 * ((N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3)) * A) :=
          mul_le_mul_of_nonneg_left hX' hm4
        _ = m ^ 4 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3)) * A := by ring
    calc C * m ^ 4 * X * A = C * (m ^ 4 * X * A) := by ring
      _ ≤ C * (m ^ 4 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3)) * A) :=
        mul_le_mul_of_nonneg_left h1 hC
      _ = C * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A := by ring
  have e1 : B1 ≤
      (2 * C1) * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A := by
    have hbase : C1 * m ^ 4 * N ^ (-(1 : ℝ) / 2) * A ≤
        C1 * m ^ 4 * (2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3))) * A := by
      have h1 : N ^ (-(1 : ℝ) / 2) * A ≤
          (2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3))) * A :=
        mul_le_mul_of_nonneg_right hcmp1 hA
      have h2 : m ^ 4 * (N ^ (-(1 : ℝ) / 2) * A) ≤
          m ^ 4 * ((2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3))) * A) :=
        mul_le_mul_of_nonneg_left h1 hm4
      calc C1 * m ^ 4 * N ^ (-(1 : ℝ) / 2) * A = C1 * (m ^ 4 * (N ^ (-(1 : ℝ) / 2) * A)) := by ring
        _ ≤ C1 * (m ^ 4 * ((2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3))) * A)) :=
          mul_le_mul_of_nonneg_left h2 hC1
        _ = C1 * m ^ 4 * (2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3))) * A := by ring
    calc B1 ≤ C1 * m ^ 4 * N ^ (-(1 : ℝ) / 2) * A := hB1
      _ ≤ C1 * m ^ 4 * (2 * (N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3))) * A := hbase
      _ = (2 * C1) * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A := by ring
  have e2 : B2 ≤
      C2 * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A :=
    le_trans hB2 (step C2 (N ^ (-(5 : ℝ) / 2)) hC2 hcmp2)
  have hcmp3 : N ^ (-(1 : ℝ)) ≤
      N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) :=
    rpow_inv_le_critical_rate hN
  have e3 : B3 ≤
      C3 * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A :=
    le_trans hB3 (step C3 (N ^ (-(1 : ℝ))) hC3 hcmp3)
  have sumC :
      C0 * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A +
      (2 * C1) * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A +
      C2 * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A +
      C3 * m ^ 4 * N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) * A =
      (C0 + 2 * C1 + C2 + C3) * m ^ 4 * N ^ (-(1 : ℝ) / 6) *
        (Real.log N) ^ ((2 : ℝ) / 3) * A := by ring
  linarith


/-- With the logarithmic factor kept, the `N^{-1/2}` mixture defect is
directly dominated by the `N^{-1/6}` rate for `N ≥ 2`. -/
lemma rpow_half_mul_log_le_critical {N : ℝ} (hN : 2 ≤ N) :
    N ^ (-(1 : ℝ) / 2) * (Real.log N) ^ ((2 : ℝ) / 3) ≤
      N ^ (-(1 : ℝ) / 6) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hNpos : 0 < N := by linarith
  have hlog : 0 ≤ (Real.log N) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hpow : N ^ (-(1 : ℝ) / 2) ≤ N ^ (-(1 : ℝ) / 6) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num
  exact mul_le_mul_of_nonneg_right hpow hlog

end RieszChaos.M15
