module
public import RepulsiveChaos.Fast.Impact.ShellDyadic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem shellWeight_radius_far (p : StressParams) (H : ℝ) (k : ℕ) :
    shellWeight p H (k+1)*shellRadius (k+1) =
      2*Real.sqrt (ProfileFamily.Cg * ell p H)*((2:ℝ)^(-(1/2:ℝ)))^k := by
  change 2*Real.sqrt (ProfileFamily.Cg * ell p H)*((2:ℝ)^k)^(-(3/2:ℝ))*(2:ℝ)^k = _
  have hp : 0 < (2:ℝ)^k := by positivity
  have he := Real.rpow_add hp (-(3/2:ℝ)) 1
  rw [Real.rpow_one] at he
  rw [mul_assoc,← he]
  rw [show -(3/2:ℝ)+1 = -(1/2:ℝ) by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (k:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]

theorem shellWeight_sum (p : StressParams) (H : ℝ) (hp : p.Valid) :
    (∑' m : ℕ, ENNReal.ofReal (shellWeight p H m*shellRadius m)) ≤
      ENNReal.ofReal (9*Real.sqrt (ProfileFamily.Cg * ell p H)*(p.N:ℝ)^(p.sigma/2)) := by
  have hNp : 1 ≤ (p.N:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp.1)
  have hσ := hp.2.2.2.2.2.1.le
  have hNpow : 1 ≤ (p.N:ℝ)^(p.sigma/2) := Real.one_le_rpow hNp (by positivity)
  have hrat : (2:ℝ)^(-(1/2:ℝ)) ≤ 3/4 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have hs : 0 < Real.sqrt 2 := by positivity
    rw [inv_le_iff_one_le_mul₀ hs]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hterm (k : ℕ) : ENNReal.ofReal (shellWeight p H (k+1)*shellRadius (k+1)) ≤
      ENNReal.ofReal (2*Real.sqrt (ProfileFamily.Cg * ell p H))*(3/4:ℝ≥0∞)^k := by
    rw [shellWeight_radius_far,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
    apply mul_le_mul_right
    exact pow_le_pow_left' (show ENNReal.ofReal ((2:ℝ)^(-(1/2:ℝ))) ≤ (3/4:ℝ≥0∞) by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      exact ENNReal.ofReal_le_ofReal hrat) _
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  refine add_le_add_right (ENNReal.tsum_le_tsum hterm) _ |>.trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  have he : (1-(3/4:ℝ≥0∞))⁻¹ = 4 := by
    have hq : (3/4:ℝ≥0∞) = ENNReal.ofReal (3/4:ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    rw [hq,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [he,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity),shellWeight,shellRadius,mul_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hNpow (Real.sqrt_nonneg (ProfileFamily.Cg * ell p H))]

end RepulsiveChaos
