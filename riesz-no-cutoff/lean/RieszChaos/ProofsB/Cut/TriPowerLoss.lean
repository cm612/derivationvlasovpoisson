module

public import RieszChaos.ProofsB.Cut.CutRepeatShellCount

@[expose] public section

namespace RieszChaos.ProofsB

open Filter

/-- The unit-velocity decomposition adds just one saturation ball to
the logarithmic shell count. -/
theorem cut_tri_log_loss {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ((Nat.log 2 N + 3 : ℕ) : ℝ) ≤ C * (N : ℝ) ^ δ := by
  obtain ⟨C,hC,hN⟩ := cut_repeat_dyadic_count δ hδ
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hN hN₀
  have hB : 1 ≤ (N : ℝ)^δ := Real.one_le_rpow (by exact_mod_cast hN₀) hδ.le
  have hC' : ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ C * (N : ℝ)^δ := by
    simpa only [Finset.card_range, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one] using hN
  have ha : ((Nat.log 2 N + 3 : ℕ) : ℝ) = ((Nat.log 2 N + 2 : ℕ) : ℝ) + 1 := by
    norm_num [Nat.cast_add]
    ring
  rw [ha]
  linarith only [hC',hB]

/-- The repeated edge's bounded-speed radius loses at most three powers
of the chosen velocity truncation, with its relative-scale exponent
unchanged. -/
theorem cut_tri_truncation_root {P p : ℝ} (hP : 1 ≤ P) (hp : 0 ≤ p) :
    (12 * (Real.sqrt (1 + (2 * P)^2))^p) ^ (3 / (1 + p)) ≤
      (12 * (3 : ℝ)^p) ^ (3 / (1 + p)) * P^3 := by
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hp₁ : 0 < 1 + p := by linarith
  have hu : Real.sqrt (1+(2*P)^2) ≤ 3*P := by
    apply (Real.sqrt_le_iff).2
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hP 2
    exact ⟨by positivity, by nlinarith only [hs]⟩
  let q := 3 / (1+p)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : p * q ≤ 3 := by
    dsimp [q]
    rw [← mul_div_assoc, div_le_iff₀ hp₁]
    linarith
  have hx : (P^p)^q ≤ P^3 := by
    rw [← Real.rpow_mul hP₀.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num; exact hq')
  calc
    _ ≤ (12 * (3*P)^p)^q := Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) hu hp) (by norm_num)) hq
    _ = (12 * (3 : ℝ)^p)^q * (P^p)^q := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hP₀.le, ← mul_assoc,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hP₀.le _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

end RieszChaos.ProofsB
