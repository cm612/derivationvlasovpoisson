module

public import RieszChaos.ProofsB.Cut.SwitchPower
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace RieszChaos.ProofsB

/-- Choose dyadic annuli up to the support radius, with a bound on both
their maximum radius and their number. -/
theorem cut_switch_dyadic_count {B L : ℝ} (hB : 0 < B) (hBL : B ≤ L) :
    ∃ n : ℕ, L < (2 : ℝ) ^ (n + 1) * B ∧ (2 : ℝ) ^ n * B ≤ 2 * L ∧
      (n : ℝ) ≤ 1 + Real.logb 2 (L / B) := by
  have hL : 0 < L := hB.trans_le hBL
  have hLB : 1 ≤ L / B := (one_le_div hB).mpr hBL
  let t := Real.logb 2 (L / B)
  have ht : 0 ≤ t := Real.logb_nonneg (by norm_num) hLB
  let n := ⌈t⌉₊
  have hnt : t ≤ (n : ℝ) := Nat.le_ceil _
  have htn : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one ht
  have hpow : (2 : ℝ) ^ t = L / B := Real.rpow_logb (by norm_num) (by norm_num)
    (div_pos hL hB)
  refine ⟨n, ?_, ?_, by linarith⟩
  · have hnt' : t < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hnt'
    rw [hpow, Real.rpow_natCast] at h
    apply (div_lt_iff₀ hB).mp h
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) htn.le
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), hpow, Real.rpow_one] at h
    calc
      _ ≤ (L / B * 2) * B := mul_le_mul_of_nonneg_right h hB.le
      _ = _ := by field_simp

end RieszChaos.ProofsB
