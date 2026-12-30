module

public import RieszChaos.ProofsB.Cut.SwitchSpeedIntegral
public import RieszChaos.ProofsB.Sign.SignSwitchVisit

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Velocity integration of the force-weighted switch majorant. -/
theorem cut_switch_speed_mean (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ v : Pos,
      let p := predictionP row
      let ρ := fun w => predictionRho row N (signB row N) (v - w)
      (∫⁻ w : Pos, ENNReal.ofReal
        (((1 + ‖w‖ ^ 2) ^ (-4 : ℝ)) * (ρ w ^ (-p) * (‖v - w‖⁻¹ + (ρ w)⁻¹)))) ≤
        ENNReal.ofReal (C * (1 + ‖v‖)) := by
  obtain ⟨C, hC, hb⟩ := velocity_weight_integral_le hrow
  refine ⟨3 * C + 2 * Real.pi, by positivity [Real.pi_pos], ?_⟩
  intro N hN v p ρ
  let θ := predictionTheta row N (signB row N)
  let G (w : Pos) := (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)
  let H (w : Pos) := G w * (1 + ‖v - w‖) * ρ w ^ (-2 * p)
  let J (w : Pos) := if ‖v - w‖ < θ then θ ^ (-p) * ‖v - w‖⁻¹ else 0
  have hH : Integrable H volume := (hb N hN v).1
  have hθ : 0 < θ := predictionTheta_pos row hN (swi_signB_pos row hN)
  have hρ (w : Pos) : 0 ≤ ρ w := (predictionRho_pos row N (signB row N) (v - w) hθ).le
  have hG (w : Pos) : 0 ≤ G w := by dsimp [G]; positivity
  have hH0 (w : Pos) : 0 ≤ H w :=
    mul_nonneg (mul_nonneg (hG w) (by positivity)) (Real.rpow_nonneg (hρ w) _)
  have hJ0 (w : Pos) : 0 ≤ J w := by
    unfold J
    split
    · exact mul_nonneg (Real.rpow_nonneg hθ.le _) (inv_nonneg.mpr (norm_nonneg _))
    · exact le_rfl
  have hG1 (w : Pos) : G w ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg ‖w‖)) (by norm_num)
  have hJ : (∫⁻ w, ENNReal.ofReal (J w)) ≤ ENNReal.ofReal (2 * Real.pi) :=
    cut_switch_speed_near_integral (show p ≤ 2 by
      have hp := predictionP_two_mul_lt_three hrow
      dsimp [p]
      linarith) (predictionTheta_pos row hN (swi_signB_pos row hN))
      (swi_theta_le_one row hrow hN) v
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (3 * H w) + ENNReal.ofReal (J w) := by
      apply lintegral_mono
      intro w
      change ENNReal.ofReal (G w * (ρ w ^ (-p) * (‖v - w‖⁻¹ + (ρ w)⁻¹))) ≤
        ENNReal.ofReal (3 * H w) + ENNReal.ofReal (J w)
      rw [← ENNReal.ofReal_add (by positivity [hH0 w]) (hJ0 w)]
      apply ENNReal.ofReal_le_ofReal
      have h := cut_switch_speed_weight row hrow hN (v-w)
      have hmajor (w : Pos) : G w * ρ w ^ (-2 * p) ≤ H w := by
        unfold H
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (hG w) (le_add_of_nonneg_right (norm_nonneg _)))
          (Real.rpow_nonneg (hρ w) _)
      calc
        _ ≤ G w * (3 * ρ w ^ (-2 * p) + J w) := mul_le_mul_of_nonneg_left h (hG w)
        _ = 3 * (G w * ρ w ^ (-2 * p)) + G w * J w := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hmajor w) (by norm_num))
          (mul_le_of_le_one_left (hJ0 w) (hG1 w))
    _ = (∫⁻ w, ENNReal.ofReal (3 * H w)) + ∫⁻ w, ENNReal.ofReal (J w) :=
      lintegral_add_left' ((hH.const_mul 3).aemeasurable.ennreal_ofReal) _
    _ ≤ ENNReal.ofReal (3 * (C * (1 + ‖v‖))) + ENNReal.ofReal (2 * Real.pi) := by
      apply add_le_add _ hJ
      rw [← ofReal_integral_eq_lintegral_ofReal (hH.const_mul 3)
        (ae_of_all _ fun w => by positivity [hH0 w]), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb N hN v).2 (by norm_num))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity [Real.pi_pos])]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg Real.pi_pos.le (norm_nonneg v)])

end RieszChaos.ProofsB
