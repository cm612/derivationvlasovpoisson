module

public import RieszChaos.ProofsB.VarSup.Block

/-! # Summability and eventual smallness of the dyadic amplitudes -/

@[expose] public section

namespace RieszChaos.ProofsB

open Filter

private theorem varSup_amplitude_le_power (D p : ℝ) :
    ∀ᶠ j : ℕ in atTop, varSupAmplitude D j ≤ ((2 ^ j : ℕ) : ℝ) ^ (-p) := by
  have harg : Tendsto (fun j : ℕ => 2 + (j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_left (by norm_num))
      tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp harg
  filter_upwards [hlog.eventually (eventually_ge_atTop (p - D))] with j hj
  have hm : 1 ≤ ((2 ^ j : ℕ) : ℝ) := by
    push_cast
    exact one_le_pow₀ (by norm_num)
  exact Real.rpow_le_rpow_of_exponent_le hm (by
    change p - D ≤ Real.log (2 + (j : ℝ)) at hj
    linarith)

theorem varSup_summable_amplitude (D : ℝ) (k : ℕ) :
    Summable (fun j : ℕ => varSupAmplitude D j * (((2 ^ j : ℕ) : ℝ) ^ k)) := by
  apply (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    |>.of_norm_bounded_eventually_nat
  filter_upwards [varSup_amplitude_le_power D ((k : ℝ) + 1)] with j hj
  let m : ℝ := ((2 ^ j : ℕ) : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  calc
    ‖varSupAmplitude D j * m ^ k‖ = varSupAmplitude D j * m ^ k :=
      Real.norm_of_nonneg (mul_nonneg (varSup_amplitude_pos D j).le (pow_nonneg hm.le _))
    _ ≤ m ^ (-(k + 1 : ℝ)) * m ^ k := mul_le_mul_of_nonneg_right hj (pow_nonneg hm.le _)
    _ = m ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast m k, ← Real.rpow_add hm]
      congr 1
      ring
    _ = (1 / 2 : ℝ) ^ j := by
      rw [Real.rpow_neg_one]
      simp [m, inv_pow, one_div]

theorem varSup_amplitude_small (D : ℝ) (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, 2 * varSupAmplitude D j ≤ ((2 ^ j : ℕ) : ℝ) ^ (-(M + 25 : ℝ)) := by
  filter_upwards [varSup_amplitude_le_power D ((M : ℝ) + 26), eventually_ge_atTop (1 : ℕ)]
    with j hj hj1
  let m : ℝ := ((2 ^ j : ℕ) : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hm2 : 2 ≤ m := by
    change (2 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ)
    push_cast
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1)
  calc
    2 * varSupAmplitude D j ≤ 2 * m ^ (-(M + 26 : ℝ)) :=
      mul_le_mul_of_nonneg_left hj (by norm_num)
    _ ≤ m * m ^ (-(M + 26 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm2 (Real.rpow_nonneg hm.le _)
    _ = m ^ (-(M + 25 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one m]
      rw [← Real.rpow_add hm]
      congr 1
      ring

end RieszChaos.ProofsB
