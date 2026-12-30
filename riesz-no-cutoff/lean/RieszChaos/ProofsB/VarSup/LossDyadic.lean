module

public import RieszChaos.ProofsB.VarSup.PhysicalBound
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The singularity is bounded by a sum of dyadic ball indicators. -/
theorem varSup_loss_dyadic {α : ℝ} (ha : 1 < α) (x y : Pos) :
    varSupSing α x y ≤ 2 + ∑' n : ℕ,
      ENNReal.ofReal ((2 ^ α) ^ (n + 1)) *
        ENNReal.ofReal (if ‖x - y‖ ≤ (1 / 2 : ℝ) ^ n then (1 : ℝ) else 0) := by
  let d : ℝ := ‖x - y‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hα : -α < 0 := by linarith
  let F : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((2 ^ α) ^ (n + 1)) *
      ENNReal.ofReal (if d ≤ (1 / 2 : ℝ) ^ n then (1 : ℝ) else 0)
  change 1 + ENNReal.ofReal (d ^ (-α)) ≤ 2 + ∑' n : ℕ, F n
  by_cases hd : d = 0
  · rw [hd, Real.zero_rpow hα.ne, ENNReal.ofReal_zero, add_zero]
    exact (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans le_self_add
  by_cases hd1 : d ≤ 1
  · have hsmall : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < d :=
      exists_pow_lt_of_lt_one (lt_of_le_of_ne hd0 (Ne.symm hd)) (by norm_num)
    have hfind : (1 / 2 : ℝ) ^ Nat.find hsmall < d := Nat.find_spec hsmall
    cases hindex : Nat.find hsmall with
    | zero =>
      rw [hindex, pow_zero] at hfind
      exact (not_lt_of_ge hd1 hfind).elim
    | succ n =>
      have hupper : d ≤ (1 / 2 : ℝ) ^ n :=
        le_of_not_gt (Nat.find_min hsmall (by rw [hindex]; omega))
      have hlower : (1 / 2 : ℝ) ^ (n + 1) < d := by simpa only [hindex] using hfind
      have hpow : d ^ (-α) ≤ (2 ^ α) ^ (n + 1) := by
        calc
          d ^ (-α) ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlower.le hα.le
          _ = (2 ^ α) ^ (n + 1) := by
            have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
            rw [← Real.rpow_natCast_mul hhalf, mul_comm, Real.rpow_mul_natCast hhalf,
              Real.rpow_neg_eq_inv_rpow]
            norm_num
      have hsingle : ENNReal.ofReal ((2 ^ α) ^ (n + 1)) ≤ ∑' k : ℕ, F k := by
        simpa only [F, ite_eq_left hupper, ENNReal.ofReal_one, mul_one] using le_tsum F n
      exact add_le_add (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        ((ENNReal.ofReal_le_ofReal hpow).trans hsingle)
  · have hpow : d ^ (-α) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_lt (lt_of_not_ge hd1)) hα.le
    calc
      1 + ENNReal.ofReal (d ^ (-α)) ≤ 1 + 1 :=
        add_le_add_right (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpow) _
      _ = 2 := by norm_num
      _ ≤ 2 + ∑' n : ℕ, F n := le_self_add

/-- Dyadic ball bounds of order two dominate the shell coefficients when α < 2. -/
theorem varSup_loss_dyadic_sum {α : ℝ} (ha : α < 2) (C : ℝ) :
    (∑' n : ℕ, ENNReal.ofReal ((2 ^ α) ^ (n + 1)) *
      ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ n)^2)) < ⊤ := by
  by_cases hC : 0 ≤ C
  · let q : ℝ := (2 : ℝ) ^ α * (1 / 2 : ℝ)^2
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq1 : q < 1 := by
      have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha
      rw [Real.rpow_two] at hlt
      dsimp [q]
      nlinarith
    have hterm (n : ℕ) :
        ENNReal.ofReal ((2 ^ α) ^ (n + 1)) *
          ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ n)^2) =
            ENNReal.ofReal (((2 : ℝ) ^ α * C) * q ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [q]
      rw [pow_succ, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
      ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left ((2 : ℝ) ^ α * C))]
    exact ENNReal.ofReal_lt_top
  · have hzero (n : ℕ) : ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ n)^2) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_lt (lt_of_not_ge hC)) (sq_nonneg _))
    simp only [hzero, mul_zero, tsum_zero, ENNReal.zero_lt_top]

end RieszChaos.ProofsB
