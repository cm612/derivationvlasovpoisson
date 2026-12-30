module

public import RieszChaos.ProofsB.SoftReverse.RvsSamM1
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace RieszChaos.ProofsB


/-- `z^{3/4} ≤ w³` when `0 ≤ z ≤ w⁴`. -/
lemma rvsAsm_pow34 {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (h : z ≤ w ^ 4) :
    z ^ (3 / 4 : ℝ) ≤ w ^ 3 := by
  have h1 : z ^ (3 / 4 : ℝ) ≤ (w ^ 4) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hz h (by norm_num)
  have h2 : (w ^ 4) ^ (3 / 4 : ℝ) = w ^ 3 := by
    rw [← Real.rpow_natCast w 4, ← Real.rpow_mul hw,
      show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  linarith

/-- Constant `K₁` in the pointwise bound on the bracket of `RvsSamErr`. -/
noncomputable def rvsAsmK1 (c1 c2 : ℝ) : ℝ := 160000 * (c1 ^ 2 + c1 * (c2 + 20 * c1) ^ 2)

/-- Constant of the pointwise bound `RvsSamErr ≤ rvsAsmKc c1 c2 / A⁵`. -/
noncomputable def rvsAsmKc (c1 c2 : ℝ) : ℝ := 2 * (rvsAsmK1 c1 c2 + 1) ^ 3 + 20 * (1 + c1)

set_option maxHeartbeats 800000 in
/-- Pointwise bound: with `N = A²⁰`, `RvsSamErr` with `R = √(c1 log N)`,
`L = c2 N^σ + c1 log N` is at most `rvsAsmKc c1 c2 / A⁵`. -/
theorem rvsAsm_err_pt (c1 c2 σ A N : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 2) (hA : 1 < A) (hN : N = A ^ 20) (M n : ℕ)
    (hM : (M : ℝ) ≤ 2 * N) (hn : N / Real.log N ≤ (n : ℝ)) (hn0 : 0 < (n : ℝ)) :
    RvsSamErr A (√(c1 * Real.log N)) (c2 * N ^ σ + c1 * Real.log N) M n
      ≤ rvsAsmKc c1 c2 / A ^ 5 := by
  have hA0 : 0 < A := by linarith
  have hlA : 0 < Real.log A := Real.log_pos hA
  have hlA1 : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos hA0
  have hℓ : Real.log N = 20 * Real.log A := by rw [hN, Real.log_pow]; norm_num
  have hℓpos : 0 < Real.log N := by rw [hℓ]; linarith
  have hℓle : Real.log N ≤ 20 * A := by rw [hℓ]; linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact one_le_pow₀ hA.le
  have hNpos : 0 < N := by linarith
  have hNne : N ≠ 0 := hNpos.ne'
  -- bounds on N^σ and on L
  have hNσ : N ^ σ ≤ A ^ 10 := by
    have h1 : N ^ σ ≤ N ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hσ
    have h2 : N ^ (1 / 2 : ℝ) = A ^ 10 := by
      rw [← Real.sqrt_eq_rpow, hN, show A ^ 20 = (A ^ 10) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    linarith
  have hA10 : A ≤ A ^ 10 := le_self_pow₀ hA.le (by norm_num)
  have hcℓ : 0 ≤ c1 * Real.log N := mul_nonneg hc1 hℓpos.le
  have hL0 : 0 ≤ c2 * N ^ σ + c1 * Real.log N :=
    add_nonneg (mul_nonneg hc2 (Real.rpow_nonneg hNpos.le _)) hcℓ
  have hLle : c2 * N ^ σ + c1 * Real.log N ≤ (c2 + 20 * c1) * A ^ 10 := by
    nlinarith [mul_le_mul_of_nonneg_left hNσ hc2, mul_le_mul_of_nonneg_left hℓle hc1,
      mul_le_mul_of_nonneg_left hA10 hc1]
  have hL2 : (c2 * N ^ σ + c1 * Real.log N) ^ 2 ≤ (c2 + 20 * c1) ^ 2 * N := by
    have h := pow_le_pow_left₀ hL0 hLle 2
    calc _ ≤ ((c2 + 20 * c1) * A ^ 10) ^ 2 := h
      _ = (c2 + 20 * c1) ^ 2 * N := by rw [hN]; ring
  have hR2 : (√(c1 * Real.log N)) ^ 2 = c1 * Real.log N :=
    Real.sq_sqrt hcℓ
  have hR0 : 0 ≤ √(c1 * Real.log N) := Real.sqrt_nonneg _
  -- u = 1/n ≤ log N / N
  have hu : (n : ℝ)⁻¹ ≤ Real.log N / N := by
    calc (n : ℝ)⁻¹ ≤ (N / Real.log N)⁻¹ := inv_anti₀ (div_pos hNpos hℓpos) hn
      _ = Real.log N / N := inv_div _ _
  have hu0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
  have hpow2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ)⁻¹) ^ 2 := by
    rw [Real.rpow_neg hn0.le, Real.rpow_two, inv_pow]
  have hpow3 : (n : ℝ) ^ (-3 : ℝ) = ((n : ℝ)⁻¹) ^ 3 := by
    rw [Real.rpow_neg hn0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_pow]
  have hK0 : 0 ≤ c1 ^ 2 + c1 * (c2 + 20 * c1) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hc1 (sq_nonneg _))
  -- the bracket X
  have hX : ((n : ℝ)⁻¹) ^ 2 * (√(c1 * Real.log N)) ^ 4
      + ((n : ℝ)⁻¹) ^ 3 * (√(c1 * Real.log N)) ^ 2 * (c2 * N ^ σ + c1 * Real.log N) ^ 2
      ≤ rvsAsmK1 c1 c2 / A ^ 36 := by
    have hR4 : (√(c1 * Real.log N)) ^ 4 = (c1 * Real.log N) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hR2]
    have t1 : ((n : ℝ)⁻¹) ^ 2 * (c1 * Real.log N) ^ 2
        ≤ (Real.log N / N) ^ 2 * (c1 * Real.log N) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu 2) (sq_nonneg _)
    have t2 : ((n : ℝ)⁻¹) ^ 3 * (c1 * Real.log N) * (c2 * N ^ σ + c1 * Real.log N) ^ 2
        ≤ (Real.log N / N) ^ 3 * (c1 * Real.log N) * ((c2 + 20 * c1) ^ 2 * N) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu 3) hcℓ) hL2 (sq_nonneg _)
        (mul_nonneg (pow_nonneg (div_nonneg hℓpos.le hNpos.le) 3) hcℓ)
    have e1 : (Real.log N / N) ^ 2 * (c1 * Real.log N) ^ 2
        + (Real.log N / N) ^ 3 * (c1 * Real.log N) * ((c2 + 20 * c1) ^ 2 * N)
        = (c1 ^ 2 + c1 * (c2 + 20 * c1) ^ 2) * (Real.log N) ^ 4 / N ^ 2 := by
      field_simp
    have hl4 : (Real.log N) ^ 4 ≤ 160000 * A ^ 4 := by
      have := pow_le_pow_left₀ hℓpos.le hℓle 4
      nlinarith [this]
    have e2 : (c1 ^ 2 + c1 * (c2 + 20 * c1) ^ 2) * (Real.log N) ^ 4 / N ^ 2
        ≤ (c1 ^ 2 + c1 * (c2 + 20 * c1) ^ 2) * (160000 * A ^ 4) / N ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl4 hK0) (sq_nonneg _)
    have e3 : (c1 ^ 2 + c1 * (c2 + 20 * c1) ^ 2) * (160000 * A ^ 4) / N ^ 2
        = rvsAsmK1 c1 c2 / A ^ 36 := by
      rw [hN]
      unfold rvsAsmK1
      field_simp
    rw [hR4, hR2]
    calc ((n : ℝ)⁻¹) ^ 2 * (c1 * Real.log N) ^ 2
          + ((n : ℝ)⁻¹) ^ 3 * (c1 * Real.log N) * (c2 * N ^ σ + c1 * Real.log N) ^ 2
        ≤ (Real.log N / N) ^ 2 * (c1 * Real.log N) ^ 2
          + (Real.log N / N) ^ 3 * (c1 * Real.log N) * ((c2 + 20 * c1) ^ 2 * N) :=
          add_le_add t1 t2
      _ = _ := e1
      _ ≤ _ := e2
      _ = _ := e3
  have hXnn : 0 ≤ ((n : ℝ)⁻¹) ^ 2 * (√(c1 * Real.log N)) ^ 4
      + ((n : ℝ)⁻¹) ^ 3 * (√(c1 * Real.log N)) ^ 2 * (c2 * N ^ σ + c1 * Real.log N) ^ 2 := by
    positivity
  have hK1 : 0 ≤ rvsAsmK1 c1 c2 := by
    unfold rvsAsmK1
    exact mul_nonneg (by norm_num) hK0
  have hc4 : rvsAsmK1 c1 c2 ≤ (rvsAsmK1 c1 c2 + 1) ^ 4 := by
    have h3 : (1 : ℝ) ≤ (rvsAsmK1 c1 c2 + 1) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ rvsAsmK1 c1 c2 + 1) (sub_nonneg.mpr h3)]
  have hXw : ((n : ℝ)⁻¹) ^ 2 * (√(c1 * Real.log N)) ^ 4
      + ((n : ℝ)⁻¹) ^ 3 * (√(c1 * Real.log N)) ^ 2 * (c2 * N ^ σ + c1 * Real.log N) ^ 2
      ≤ ((rvsAsmK1 c1 c2 + 1) / A ^ 9) ^ 4 := by
    calc _ ≤ rvsAsmK1 c1 c2 / A ^ 36 := hX
      _ ≤ (rvsAsmK1 c1 c2 + 1) ^ 4 / A ^ 36 :=
          div_le_div_of_nonneg_right hc4 (pow_pos hA0 36).le
      _ = ((rvsAsmK1 c1 c2 + 1) / A ^ 9) ^ 4 := by rw [div_pow]; ring
  have hwnn : 0 ≤ (rvsAsmK1 c1 c2 + 1) / A ^ 9 :=
    div_nonneg (by linarith) (pow_pos hA0 9).le
  have hT34 := rvsAsm_pow34 hXnn hwnn hXw
  have hterm1 : A ^ 2 * (M : ℝ) * ((n : ℝ)⁻¹ ^ 2 * (√(c1 * Real.log N)) ^ 4
      + (n : ℝ)⁻¹ ^ 3 * (√(c1 * Real.log N)) ^ 2 * (c2 * N ^ σ + c1 * Real.log N) ^ 2)
        ^ (3 / 4 : ℝ) ≤ 2 * (rvsAsmK1 c1 c2 + 1) ^ 3 / A ^ 5 := by
    calc _ ≤ A ^ 2 * (2 * N) * ((rvsAsmK1 c1 c2 + 1) / A ^ 9) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM (sq_nonneg A)) hT34
            (Real.rpow_nonneg hXnn _) (mul_nonneg (sq_nonneg A) (by linarith))
      _ = 2 * (rvsAsmK1 c1 c2 + 1) ^ 3 / A ^ 5 := by
          rw [hN]
          field_simp
  -- the second term
  have hs2 : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hn0.le]
  have hT0 : 0 ≤ A ^ 2 * √(c1 * Real.log N) * (√(n : ℝ))⁻¹ := by positivity
  have hB0 : 0 ≤ 20 * (1 + c1) / A ^ 5 :=
    div_nonneg (by linarith) (pow_pos hA0 5).le
  have hT2 : (A ^ 2 * √(c1 * Real.log N) * (√(n : ℝ))⁻¹) ^ 2 ≤ (20 * (1 + c1) / A ^ 5) ^ 2 := by
    calc (A ^ 2 * √(c1 * Real.log N) * (√(n : ℝ))⁻¹) ^ 2
        = A ^ 4 * (c1 * Real.log N) * (n : ℝ)⁻¹ := by
          rw [mul_pow, mul_pow, hR2, hs2]
          ring
      _ ≤ A ^ 4 * (c1 * Real.log N) * (Real.log N / N) :=
          mul_le_mul_of_nonneg_left hu (mul_nonneg (pow_nonneg hA0.le 4) hcℓ)
      _ = c1 * (Real.log N) ^ 2 / A ^ 16 := by
          rw [hN]
          field_simp
      _ ≤ c1 * (20 * A) ^ 2 / A ^ 16 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓpos.le hℓle 2) hc1) (pow_pos hA0 16).le
      _ = 400 * c1 * A ^ 2 / A ^ 16 := by ring
      _ ≤ (20 * (1 + c1) / A ^ 5) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hA0 16) (pow_pos (pow_pos hA0 5) 2)]
          have h4 : (1 : ℝ) ≤ A ^ 4 := one_le_pow₀ hA.le
          have h5 : (1 + c1) ^ 2 ≤ (1 + c1) ^ 2 * A ^ 4 := le_mul_of_one_le_right (sq_nonneg _) h4
          have key : c1 ≤ (1 + c1) ^ 2 * A ^ 4 := by nlinarith [sq_nonneg c1]
          nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 400 * A ^ 12)]
  have hterm2 : A ^ 2 * √(c1 * Real.log N) * (√(n : ℝ))⁻¹ ≤ 20 * (1 + c1) / A ^ 5 :=
    (pow_le_pow_iff_left₀ hT0 hB0 two_ne_zero).mp hT2
  unfold RvsSamErr
  rw [hpow2, hpow3]
  have hKc : rvsAsmKc c1 c2 / A ^ 5
      = 2 * (rvsAsmK1 c1 c2 + 1) ^ 3 / A ^ 5 + 20 * (1 + c1) / A ^ 5 := by
    unfold rvsAsmKc
    ring
  rw [hKc]
  exact add_le_add hterm1 hterm2


/-- `log (A²⁰) = 20 log A` in the form `(1/2) log A = (1/40) log N`. -/
lemma rvsAsm_half_log {A N : ℝ} (hA : 0 < A) (hN : N = A ^ 20) :
    (1 / 2 : ℝ) * Real.log A = (1 / 40 : ℝ) * Real.log N := by
  rw [hN, Real.log_pow]
  push_cast
  ring


/-- Truncation scale `A = N^{1/20}`. -/
noncomputable def rvsAsmA (N : ℝ) : ℝ := N ^ (1 / 20 : ℝ)

lemma rvsAsmA_pow20 {N : ℝ} (hN : 0 ≤ N) : rvsAsmA N ^ 20 = N := by
  unfold rvsAsmA
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
  norm_num

lemma rvsAsmA_gt_one {N : ℝ} (hN : 1 < N) : 1 < rvsAsmA N :=
  Real.one_lt_rpow hN (by norm_num)

lemma rvsAsmA_tendsto {Nq : ℕ → ℝ} (hN : Tendsto Nq atTop atTop) :
    Tendsto (fun j => rvsAsmA (Nq j)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hN

/-- `exp(50 B) ≤ A^{1/2}` when `B ≤ (1/2000) log N` and `N = A²⁰`. -/
lemma rvsAsm_exp_le {A N B : ℝ} (hA : 1 < A) (hN : N = A ^ 20)
    (hB : B ≤ (1 / 2000) * Real.log N) :
    Real.exp (50 * B) ≤ A ^ (1 / 2 : ℝ) := by
  have hA0 : 0 < A := by linarith
  have hlog : Real.log N = 20 * Real.log A := by
    rw [hN, Real.log_pow]
    norm_num
  rw [Real.rpow_def_of_pos hA0]
  apply Real.exp_le_exp.mpr
  rw [hlog] at hB
  linarith

set_option maxHeartbeats 800000 in
/-- Sequence form of the error estimate: `RvsSamErr → 0` along `N_j → ∞`. -/
theorem rvsAsm_err_tendsto (c1 c2 σ : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 2) (Nq : ℕ → ℝ) (hN : Tendsto Nq atTop atTop) (M n : ℕ → ℕ)
    (hM : ∀ᶠ j in atTop, (M j : ℝ) ≤ 2 * Nq j)
    (hn : ∀ᶠ j in atTop, Nq j / Real.log (Nq j) ≤ (n j : ℝ)) :
    Tendsto (fun j => RvsSamErr (rvsAsmA (Nq j)) (√(c1 * Real.log (Nq j)))
      (c2 * Nq j ^ σ + c1 * Real.log (Nq j)) (M j) (n j)) atTop (𝓝 0) := by
  have hev1 : ∀ᶠ j in atTop, 1 < Nq j := hN.eventually_gt_atTop 1
  have hup : Tendsto (fun j => rvsAsmKc c1 c2 / (rvsAsmA (Nq j)) ^ 5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (5 : ℕ) ≠ 0)).comp (rvsAsmA_tendsto hN))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hev1] with j hj
    exact rvsSamErr_nonneg _ _ _ _ _ (Real.sqrt_nonneg _)
  · filter_upwards [hev1, hM, hn] with j hj hMj hnj
    have hlog : 0 < Real.log (Nq j) := Real.log_pos hj
    have hNpos : 0 < Nq j := by linarith
    have hA : 1 < rvsAsmA (Nq j) := rvsAsmA_gt_one hj
    have hNA : Nq j = rvsAsmA (Nq j) ^ 20 := (rvsAsmA_pow20 hNpos.le).symm
    have hn0 : (0 : ℝ) < (n j : ℝ) := lt_of_lt_of_le (div_pos hNpos hlog) hnj
    exact rvsAsm_err_pt c1 c2 σ (rvsAsmA (Nq j)) (Nq j) hc1 hc2 hσ0 hσ hA hNA (M j) (n j)
      hMj hnj hn0

/-- The exponential factors: `A⁻¹ exp(50B)` and `A⁻² exp(50B)` tend to `0` when
`B_j ≤ (1/2000) log N_j`. -/
theorem rvsAsm_exp_tendsto (Nq : ℕ → ℝ) (hN : Tendsto Nq atTop atTop) (Bq : ℕ → ℝ)
    (hB : ∀ᶠ j in atTop, Bq j ≤ (1 / 2000) * Real.log (Nq j)) :
    Tendsto (fun j => (rvsAsmA (Nq j))⁻¹ * Real.exp (50 * Bq j)) atTop (𝓝 0) ∧
    Tendsto (fun j => ((rvsAsmA (Nq j))⁻¹) ^ 2 * Real.exp (50 * Bq j)) atTop (𝓝 0) := by
  have hev1 : ∀ᶠ j in atTop, 1 < Nq j := hN.eventually_gt_atTop 1
  have hAt := rvsAsmA_tendsto hN
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hAt) ?_ ?_
    · filter_upwards [hev1] with j hj
      have hA0 : 0 < rvsAsmA (Nq j) := by linarith [rvsAsmA_gt_one hj]
      exact mul_nonneg (inv_nonneg.mpr hA0.le) (Real.exp_pos _).le
    · filter_upwards [hev1, hB] with j hj hBj
      have hA : 1 < rvsAsmA (Nq j) := rvsAsmA_gt_one hj
      have hA0 : 0 < rvsAsmA (Nq j) := by linarith
      have hNA : Nq j = rvsAsmA (Nq j) ^ 20 := (rvsAsmA_pow20 (by linarith)).symm
      have hex := rvsAsm_exp_le hA hNA hBj
      have hinv : rvsAsmA (Nq j) ^ (-(1 / 2 : ℝ))
          = (rvsAsmA (Nq j))⁻¹ * rvsAsmA (Nq j) ^ (1 / 2 : ℝ) := by
        rw [show -(1 / 2 : ℝ) = -1 + 1 / 2 by norm_num, Real.rpow_add hA0, Real.rpow_neg_one]
      show (rvsAsmA (Nq j))⁻¹ * Real.exp (50 * Bq j) ≤ rvsAsmA (Nq j) ^ (-(1 / 2 : ℝ))
      rw [hinv]
      exact mul_le_mul_of_nonneg_left hex (inv_nonneg.mpr hA0.le)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hAt) ?_ ?_
    · filter_upwards [hev1] with j hj
      have hA0 : 0 < rvsAsmA (Nq j) := by linarith [rvsAsmA_gt_one hj]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hA0.le) 2) (Real.exp_pos _).le
    · filter_upwards [hev1, hB] with j hj hBj
      have hA : 1 < rvsAsmA (Nq j) := rvsAsmA_gt_one hj
      have hA0 : 0 < rvsAsmA (Nq j) := by linarith
      have hNA : Nq j = rvsAsmA (Nq j) ^ 20 := (rvsAsmA_pow20 (by linarith)).symm
      have hex := rvsAsm_exp_le hA hNA hBj
      have hinv : rvsAsmA (Nq j) ^ (-(3 / 2 : ℝ))
          = ((rvsAsmA (Nq j))⁻¹) ^ 2 * rvsAsmA (Nq j) ^ (1 / 2 : ℝ) := by
        rw [show -(3 / 2 : ℝ) = -1 + -1 + 1 / 2 by norm_num, Real.rpow_add hA0,
          Real.rpow_add hA0, Real.rpow_neg_one]
        ring
      show ((rvsAsmA (Nq j))⁻¹) ^ 2 * Real.exp (50 * Bq j) ≤ rvsAsmA (Nq j) ^ (-(3 / 2 : ℝ))
      rw [hinv]
      exact mul_le_mul_of_nonneg_left hex (pow_nonneg (inv_nonneg.mpr hA0.le) 2)


end RieszChaos.ProofsB
