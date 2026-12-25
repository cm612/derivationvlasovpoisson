module

public import ChaosF.Section7.Proofs.StgBudget

/-! # Source clause, part H2: eventual bounds for the scale budget (prefix `sts_`)

`sts_ev`: a constant is eventually below a positive power of `N`.
`sts_logpow`: powers of the logarithm are eventually below a positive power of `N` (copy of `wb_log_le`).
`sts_budget_good`: the constants used in `sts_budget` (`K = (|C|+1) L^m`, `2 K^3 ≤ N^{10^-5}`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Filter Topology

theorem sts_ev (a e : ℝ) (he : 0 < e) : ∀ᶠ N : ℕ in atTop, a ≤ (N : ℝ) ^ e := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  exact h1.eventually_ge_atTop a

theorem sts_logpow (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, logScale N ^ m ≤ (N : ℝ) ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (half_pos hδ)).bound one_pos
  have h2 : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [h2.eventually h, eventually_ge_atTop 2] with N hN hN2
  have hN2' : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hL : 0 ≤ Real.log (2 * (N:ℝ)) := Real.log_nonneg (by linarith)
  rw [one_mul, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
  have e : (N : ℝ) ^ δ = ((N:ℝ) ^ (2:ℕ)) ^ (δ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hlog : logScale N = Real.log (2 * (N:ℝ)) := rfl
  rw [hlog, e]
  exact hN.trans (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity))

theorem sts_budget_good (C : ℝ) (m : ℕ) : ∀ᶠ N : ℕ in atTop,
    1 ≤ logScale N ∧ 2 ≤ (N : ℝ) ∧
    2 * ((|C| + 1) * logScale N ^ m) ^ 3 ≤ (N : ℝ) ^ (1 / 100000 : ℝ) ∧
    2 ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := by
  have hA := sts_ev (2 * (|C| + 1) ^ 3) (1 / 200000) (by norm_num)
  have hB := sts_logpow m (δ := 1 / 600000) (by norm_num)
  have hC := sts_ev 2 (1 / 100000) (by norm_num)
  filter_upwards [hA, hB, hC, eventually_ge_atTop 2] with N hA hB hC hN
  have hx2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 ≤ logScale N := by linarith [stg_log_ge_one N hN]
  have hL3 : (logScale N ^ m) ^ 3 ≤ ((N : ℝ) ^ (1 / 600000 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (pow_nonneg hL0 m) hB 3
  have hN3 : ((N : ℝ) ^ (1 / 600000 : ℝ)) ^ 3 = (N : ℝ) ^ (1 / 200000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hsplit : (N : ℝ) ^ (1 / 100000 : ℝ) = (N : ℝ) ^ (1 / 200000 : ℝ) * (N : ℝ) ^ (1 / 200000 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  refine ⟨stg_log_ge_one N hN, hx2, ?_, hC⟩
  calc 2 * ((|C| + 1) * logScale N ^ m) ^ 3 = (2 * (|C| + 1) ^ 3) * (logScale N ^ m) ^ 3 := by ring
    _ ≤ (N : ℝ) ^ (1 / 200000 : ℝ) * ((N : ℝ) ^ (1 / 600000 : ℝ)) ^ 3 :=
        mul_le_mul hA hL3 (pow_nonneg (pow_nonneg hL0 m) 3) (by positivity)
    _ = (N : ℝ) ^ (1 / 100000 : ℝ) := by rw [hN3, hsplit]

end ChaosF.Proofs
