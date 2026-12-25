module

public import ChaosF.Section7.RestartDefs

/-! # Exponent budgets for the strong edges (Job SE, `stg_strong_edges_test`)

Exponents of `N` in units of `eta = 10^-6` (`N^(-1) = N^(-1000000 eta)`); sources: `Setting/Scales.lean`, `RestartDefs.lean`.
* `charge N = N^(-1)`, `scTau = N^(-100194 eta)`, `scRf = N^(-501919 eta)`, `scRdir = N^(-580312 eta)`,
* `likelihoodScale = N^(100315 eta)`, `scH = N^(-260880 eta)`, `gg = charge tau / R^2 = N^(-96356 eta)`.

Checks (budgets `tiny L c = N^(-c) (p h)`):
* partner: `N R_d^2 = N^(-160624 eta)`; `p h >= p scH = N^(-160565 eta)` (inner level, the worst): `-160624 <= -10 - 160565`, so `c = 1/100000`.
* third: `N h R^2 g^4 = h N^(-389262 eta)` and `p h = N^(100315 eta) h`: `-389262 <= -100000 + 100315`, so `c = 1/10`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

theorem stg_rpow_nat (x a : ℝ) (hx : 0 ≤ x) (n : ℕ) : (x ^ a) ^ n = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]

theorem stg_powScale_eq (j : ℤ) (N : ℕ) : powScale j N = (N : ℝ) ^ ((j : ℝ) * eta) := rfl

theorem stg_charge_eq (N : ℕ) : charge N = (N : ℝ) ^ (-1 : ℝ) := by
  rw [Real.rpow_neg_one]
  rfl

theorem stg_scTau_eq (N : ℕ) : scTau N = (N : ℝ) ^ ((-100194 : ℝ) * eta) := by
  rw [scTau, stg_powScale_eq]
  norm_num

theorem stg_scRf_eq (N : ℕ) : scRf N = (N : ℝ) ^ ((-501919 : ℝ) * eta) := by
  rw [scRf, stg_powScale_eq]
  norm_num

theorem stg_scH_eq (N : ℕ) : scH N = (N : ℝ) ^ ((-260880 : ℝ) * eta) := by
  rw [scH, stg_powScale_eq]
  norm_num

theorem stg_p_eq (N : ℕ) : likelihoodScale N = (N : ℝ) ^ ((100315 : ℝ) * eta) := by
  rw [likelihoodScale_eq, stg_powScale_eq]
  norm_num

theorem stg_scRdir_eq (N : ℕ) (hN : 0 < (N : ℝ)) : scRdir N = (N : ℝ) ^ ((-580312 : ℝ) * eta) := by
  rw [scRdir, scRf, stg_powScale_eq, stg_powScale_eq, ← Real.rpow_add hN]
  congr 1
  push_cast
  ring

theorem stg_gg_eq (N : ℕ) (hN : 0 < (N : ℝ)) :
    gg N = (N : ℝ) ^ ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta)) := by
  unfold gg
  rw [stg_charge_eq, stg_scTau_eq, stg_scRf_eq, stg_rpow_nat _ _ hN.le 2]
  rw [div_eq_mul_inv, ← Real.rpow_neg hN.le, ← Real.rpow_add hN, ← Real.rpow_add hN]
  norm_num

/-- The partner clause budget: `N R_d^2 <= N^(-c) p h` for `h >= scH` (the inner level is the worst case). -/
theorem stg_partner_budget (N : ℕ) (hN : 2 ≤ N) (h : ℝ) (hh : scH N ≤ h) :
    (N : ℝ) * scRdir N ^ 2 ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) * (likelihoodScale N * h) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have e1 : (N : ℝ) * scRdir N ^ 2 = (N : ℝ) ^ ((-160624 : ℝ) * eta) := by
    rw [stg_scRdir_eq N hN0, stg_rpow_nat _ _ hN0.le 2,
      show (-160624 : ℝ) * eta = 1 + ((2 : ℕ) : ℝ) * ((-580312 : ℝ) * eta) by simp only [eta]; norm_num,
      Real.rpow_add hN0, Real.rpow_one]
  have key : (N : ℝ) ^ ((-160624 : ℝ) * eta) ≤
      (N : ℝ) ^ (-(1 / 100000 : ℝ)) * ((N : ℝ) ^ ((100315 : ℝ) * eta) * (N : ℝ) ^ ((-260880 : ℝ) * eta)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    simp only [eta]
    norm_num
  have hs : (N : ℝ) ^ ((-260880 : ℝ) * eta) ≤ h := by rw [← stg_scH_eq]; exact hh
  calc (N : ℝ) * scRdir N ^ 2 = (N : ℝ) ^ ((-160624 : ℝ) * eta) := e1
    _ ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) * ((N : ℝ) ^ ((100315 : ℝ) * eta) * (N : ℝ) ^ ((-260880 : ℝ) * eta)) := key
    _ ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) * (likelihoodScale N * h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [stg_p_eq]
      exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The third clause budget: `N h R^2 g^4 <= N^(-c) p h` with `g = gg N = q tau / R^2`, `c = 1/10`, for `h >= 0`. -/
theorem stg_third_budget (N : ℕ) (hN : 2 ≤ N) (h : ℝ) (hh : 0 ≤ h) :
    (N : ℝ) * h * scRf N ^ 2 * gg N ^ 4 ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * h) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have e1 : (N : ℝ) * h * scRf N ^ 2 * gg N ^ 4 =
      h * (N : ℝ) ^ ((1 : ℝ) + ((2 : ℕ) : ℝ) * ((-501919 : ℝ) * eta) + ((4 : ℕ) : ℝ) *
        ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta))) := by
    rw [stg_scRf_eq N, stg_gg_eq N hN0, stg_rpow_nat _ _ hN0.le 2, stg_rpow_nat _ _ hN0.le 4,
      Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    ring
  have key : (N : ℝ) ^ ((1 : ℝ) + ((2 : ℕ) : ℝ) * ((-501919 : ℝ) * eta) + ((4 : ℕ) : ℝ) *
        ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta))) ≤
      (N : ℝ) ^ (-(1 / 10 : ℝ)) * (N : ℝ) ^ ((100315 : ℝ) * eta) := by
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    simp only [eta]
    norm_num
  calc (N : ℝ) * h * scRf N ^ 2 * gg N ^ 4 = h * (N : ℝ) ^ ((1 : ℝ) + ((2 : ℕ) : ℝ) * ((-501919 : ℝ) * eta) +
        ((4 : ℕ) : ℝ) * ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta))) := e1
    _ ≤ h * ((N : ℝ) ^ (-(1 / 10 : ℝ)) * (N : ℝ) ^ ((100315 : ℝ) * eta)) := mul_le_mul_of_nonneg_left key hh
    _ = (N : ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * h) := by
      rw [stg_p_eq]
      ring

/-- The worst-case level check of the partner clause, for any `N ≥ 2` with the inner scale. -/
theorem stg_log_ge_one (N : ℕ) (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold logScale RepulsiveChaos.logScale
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- Exponent budget of the clause `third`: `N² τ ρ h' g⁴ R² ≤ N^{-1/10} p h` for `h' ≤ N^{15295 η} h`. -/
theorem stg_third_budget2 (N : ℕ) (hN : 2 ≤ N) (h h' : ℝ) (hh : 0 ≤ h) (hh' : h' ≤ powScale 15295 N * h) :
    (N : ℝ) ^ 2 * scTau N * scRho N * h' * gg N ^ 4 * scRf N ^ 2 ≤
      (N : ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * h) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hρ : scRho N = (N : ℝ) ^ ((-565751 : ℝ) * eta) := by rw [scRho, stg_powScale_eq]; norm_num
  have h15 : powScale 15295 N = (N : ℝ) ^ ((15295 : ℝ) * eta) := by rw [stg_powScale_eq]; norm_num
  have hτ0 : 0 ≤ scTau N := by rw [stg_scTau_eq]; positivity
  have hρ0 : 0 ≤ scRho N := by rw [hρ]; positivity
  have hg0 : 0 ≤ gg N := by rw [stg_gg_eq N hN0]; positivity
  have e1 : (N : ℝ) ^ 2 * scTau N * scRho N * (powScale 15295 N * h) * gg N ^ 4 * scRf N ^ 2 =
      h * (N : ℝ) ^ (((2 : ℕ) : ℝ) + (-100194 : ℝ) * eta + (-565751 : ℝ) * eta + (15295 : ℝ) * eta +
        ((4 : ℕ) : ℝ) * ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta)) +
        ((2 : ℕ) : ℝ) * ((-501919 : ℝ) * eta)) := by
    rw [stg_scTau_eq, hρ, h15, stg_gg_eq N hN0, stg_scRf_eq, stg_rpow_nat _ _ hN0.le 4,
      stg_rpow_nat _ _ hN0.le 2, ← Real.rpow_natCast (N : ℝ) 2]
    simp only [Real.rpow_add hN0]
    ring
  have key : (N : ℝ) ^ (((2 : ℕ) : ℝ) + (-100194 : ℝ) * eta + (-565751 : ℝ) * eta + (15295 : ℝ) * eta +
        ((4 : ℕ) : ℝ) * ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta)) +
        ((2 : ℕ) : ℝ) * ((-501919 : ℝ) * eta)) ≤
      (N : ℝ) ^ (-(1 / 10 : ℝ)) * (N : ℝ) ^ ((100315 : ℝ) * eta) := by
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    simp only [eta]
    norm_num
  calc (N : ℝ) ^ 2 * scTau N * scRho N * h' * gg N ^ 4 * scRf N ^ 2
      ≤ (N : ℝ) ^ 2 * scTau N * scRho N * (powScale 15295 N * h) * gg N ^ 4 * scRf N ^ 2 := by gcongr
    _ = _ := e1
    _ ≤ h * ((N : ℝ) ^ (-(1 / 10 : ℝ)) * (N : ℝ) ^ ((100315 : ℝ) * eta)) := mul_le_mul_of_nonneg_left key hh
    _ = (N : ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * h) := by rw [stg_p_eq]; ring

end ChaosF.Proofs
