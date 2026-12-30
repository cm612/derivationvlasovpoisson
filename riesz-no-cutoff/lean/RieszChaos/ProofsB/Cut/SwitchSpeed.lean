module

public import RieszChaos.ProofsB.Cut.SwitchGeom

@[expose] public section

namespace RieszChaos.ProofsB

/-- Separate the integrable singularity at zero relative speed from the
usual switch velocity weight. -/
theorem cut_switch_speed_weight (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (W : Pos) :
    let p := predictionP row
    let θ := predictionTheta row N (signB row N)
    let ρ := predictionRho row N (signB row N) W
    ρ ^ (-p) * (‖W‖⁻¹ + ρ⁻¹) ≤
      3 * ρ ^ (-2 * p) + (if ‖W‖ < θ then θ ^ (-p) * ‖W‖⁻¹ else 0) := by
  intro p θ ρ
  have hp : 1 ≤ p := predictionP_one_le hrow
  have hθ : 0 < θ := predictionTheta_pos row hN (swi_signB_pos row hN)
  have hθ1 : θ ≤ 1 := swi_theta_le_one row hrow hN
  have hρ : 0 < ρ := predictionRho_pos row N (signB row N) W hθ
  have hρ1 : ρ ≤ 1 := swi_rho_le_one row N (signB row N) hθ1 hθ.le W
  have hbase : ρ ^ (-p) * ρ⁻¹ ≤ ρ ^ (-2 * p) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hbig : 0 ≤ ρ ^ (-2 * p) := by positivity
  have hρθ : θ ≤ ρ := by
    dsimp [ρ, predictionRho]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have ht : θ ^ 2 ≤ 1 := by nlinarith
    change θ ^ 2 * (1 + ‖W‖ ^ 2) ≤ θ ^ 2 + ‖W‖ ^ 2
    nlinarith [mul_nonneg (sq_nonneg ‖W‖) (sub_nonneg.mpr ht)]
  rw [mul_add]
  by_cases hWθ : ‖W‖ < θ
  · rw [if_pos hWθ]
    have hnear := Real.rpow_le_rpow_of_nonpos hθ hρθ (show -p ≤ 0 by linarith)
    have hterm := mul_le_mul_of_nonneg_right hnear (inv_nonneg.mpr (norm_nonneg W))
    linarith
  · rw [if_neg hWθ, add_zero]
    have hW : 0 < ‖W‖ := hθ.trans_le (le_of_not_gt hWθ)
    have hρW : ρ ≤ 2 * ‖W‖ := by
      dsimp [ρ, predictionRho]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      change θ ^ 2 + ‖W‖ ^ 2 ≤ (2 * ‖W‖) ^ 2 * (1 + ‖W‖ ^ 2)
      have hθW : θ ^ 2 ≤ ‖W‖ ^ 2 :=
        pow_le_pow_left₀ hθ.le (le_of_not_gt hWθ) 2
      nlinarith [sq_nonneg (‖W‖ ^ 2)]
    have hInv : ‖W‖⁻¹ ≤ 2 * ρ⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hρ).mpr
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hW).mpr (by simpa only [mul_comm] using hρW)
    have hterm := mul_le_mul_of_nonneg_left hInv (Real.rpow_nonneg hρ.le (-p))
    linarith

end RieszChaos.ProofsB
