module

public import RieszChaos.ProofsB.Cut.MixJetWeight

@[expose] public section
namespace RieszChaos.ProofsB

/-- Two powers of the discarded score leave a square root of the density
and a quarter-power of the threshold. -/
theorem cut_outer_fraction {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    (c / (u+c))^2 ≤ c^((1:ℝ)/4) * u^(-((1:ℝ)/4)) := by
  have ht : 0 ≤ c / (u+c) := by positivity
  have ht' : c / (u+c) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : c / (u+c) ≤ c / u := div_le_div_of_nonneg_left hc.le hu (by linarith)
  rw [Real.rpow_neg hu.le,← div_eq_mul_inv,← Real.div_rpow hc.le hu.le,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) ht' (by norm_num : (1:ℝ)/4 ≤ (2:ℕ))).trans
    (Real.rpow_le_rpow ht he (by norm_num))

theorem cut_outer_fraction_bound {u c A J C : ℝ} (hu : 0 < u) (hc : 0 < c) (hJ : 0 < J)
    (hC : 0 ≤ C) (hA : u * J^16 ≤ A) {v : Pos} (hv : ‖v‖ ≤ C*u^(-((1:ℝ)/8))) :
    u * ‖(c/(u+c)) • v‖^2 ≤ (C^2 * Real.sqrt A * c^((1:ℝ)/4))*J^(-(8:ℝ)) := by
  have hpow : u * u^(-((1:ℝ)/4)) * (u^(-((1:ℝ)/8)))^2 = Real.sqrt u := by
    rw [← Real.rpow_mul_natCast hu.le,mul_comm u (u^(-((1:ℝ)/4))),← Real.rpow_add_one hu.ne',← Real.rpow_add hu,Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hroot : Real.sqrt u ≤ Real.sqrt A * J^(-(8:ℝ)) := by
    have H := Real.sqrt_le_sqrt hA
    rw [Real.sqrt_mul hu.le,show (16:ℕ) = 8*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)] at H
    rw [Real.rpow_neg hJ.le,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr H
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
  calc
    _ ≤ u*((c^((1:ℝ)/4)*u^(-((1:ℝ)/4)))*(C*u^(-((1:ℝ)/8)))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (cut_outer_fraction hu hc)
        (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity) (by positivity)) hu.le
    _ = C^2*c^((1:ℝ)/4)*Real.sqrt u := by rw [← hpow]; ring
    _ ≤ C^2*c^((1:ℝ)/4)*(Real.sqrt A*J^(-(8:ℝ))) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by ring

end RieszChaos.ProofsB
