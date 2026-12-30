module

public import RieszChaos.Infra.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace RieszChaos.ProofsB

open Filter

/-- A logarithmic dyadic shell count is subpolynomial, including at `d = 0`. -/
theorem cut_repeat_dyadic_count :
    StarBound (fun N => ((Finset.range (Nat.log 2 N + 2)).card : ℝ)) (fun _ => 1) := by
  intro η hη
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(η * Real.log 2)⁻¹ + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hp := Real.rpow_pos_of_pos hN0 η
  have hpow := Real.one_le_rpow hN1 hη.le
  have hl := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hN0] at hl
  have hlogb : Real.logb 2 (N : ℝ) ≤ (η * Real.log 2)⁻¹ * (N : ℝ) ^ η := by
    rw [Real.logb, div_le_iff₀ hlog, inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos hη hlog)]
    nlinarith [mul_le_mul_of_nonneg_right (show η * Real.log (N : ℝ) ≤ (N : ℝ) ^ η by linarith) hlog.le]
  have hcount : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) := Real.natLog_le_logb N 2
  rw [Finset.card_range, Real.norm_of_nonneg (by positivity), Nat.cast_add,
    norm_one, mul_one, add_mul, Nat.cast_ofNat]
  exact add_le_add (hcount.trans hlogb) (by simpa using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))

/-- Descending dyadic shells cover the full annulus using logarithmically
many indices when the ratio of outer to inner radius is at most `N`. -/
theorem cut_repeat_dyadic_cover {N : ℕ} {a R x : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hxR : x ≤ 2 * R) (hRa : R ≤ (N : ℝ) * a) :
    ∃ j ∈ Finset.range (Nat.log 2 N + 2),
      R / (2 : ℝ) ^ j ≤ x ∧ x ≤ 2 * (R / (2 : ℝ) ^ j) := by
  have hx : 0 < x := ha.trans_le hax
  have hR : 0 < R := by linarith
  let y := 2 * R / x
  have hy : 1 ≤ y := (le_div_iff₀ hx).2 (by simpa using hxR)
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hyN : y ≤ 2 * (N : ℝ) := by
    apply (div_le_iff₀ hx).2
    have hh := mul_le_mul_of_nonneg_left hax (show 0 ≤ (N : ℝ) by positivity)
    nlinarith
  have htwo : (1 : ℝ) < 2 := by norm_num
  let j := ⌊Real.logb 2 y⌋₊
  have hj₁ : (2 : ℝ) ^ j ≤ y := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le htwo hy0).1 (Nat.floor_le (Real.logb_nonneg htwo hy))
  have hj₂ : y < (2 : ℝ) ^ (j + 1) := by
    rw [← Real.rpow_natCast]
    refine (Real.logb_lt_iff_lt_rpow htwo hy0).1 ?_
    simpa only [Nat.cast_add, Nat.cast_one, j] using Nat.lt_floor_add_one (Real.logb 2 y)
  have hjN : j < Nat.log 2 N + 2 := by
    apply lt_of_not_ge
    intro hj
    have hn := Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) N
    have hn' : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hn
    have hp := pow_le_pow_right₀ htwo.le hj
    rw [show Nat.log 2 N + 2 = (Nat.log 2 N + 1) + 1 by omega, pow_succ] at hp
    linarith
  refine ⟨j, Finset.mem_range.mpr hjN, ?_, ?_⟩
  · have hp := (div_lt_iff₀ hx).1 hj₂
    rw [pow_succ] at hp
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).2
    nlinarith only [hp]
  · have hp := (le_div_iff₀ hx).1 hj₁
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).2
    simpa [mul_comm] using hp

end RieszChaos.ProofsB
