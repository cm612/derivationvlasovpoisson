module

public import RieszChaos.ProofsB.Cut.SwitchGeom
public import RieszChaos.ProofsB.RieszFlowPotential

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Force-weighted volume of the ball at the switch radius. -/
theorem cut_switch_near_ball {α : ℝ} (hα : α < 3) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {W : Pos} (hW : W ≠ 0) :
    let B := predictionRadius row N (signB row N) W
    let ρ := predictionRho row N (signB row N) W
    (∫⁻ Y in Metric.ball (0 : Pos) (2 * B), ENNReal.ofReal
        (‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹))) ≤
      ENNReal.ofReal ((2 / ‖W‖ + ρ⁻¹) * (4 * Real.pi * (2 * B) ^ (3 - α) / (3 - α))) := by
  intro B ρ
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hρ : 0 < ρ := predictionRho_pos row N (signB row N) W
    (predictionTheta_pos row hN (swi_signB_pos row hN))
  have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hW
  let M := 2 / ‖W‖ + ρ⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let S := Metric.ball (0 : Pos) (2 * B)
  have hI : IntegrableOn (fun Y : Pos => ‖Y‖ ^ (-α)) S volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := α) hα (by positivity)
  calc
    _ ≤ ∫⁻ Y in S, ENNReal.ofReal (M * ‖Y‖ ^ (-α)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with Y hY
      apply ENNReal.ofReal_le_ofReal
      have hlt : ‖Y‖ < 2 * B := by simpa only [S, Metric.mem_ball, dist_zero_right] using hY
      have hr := hlt.le
      have hτ := (le_div_iff₀ hWn).mpr
        ((cut_switchMinimizer_mul_norm_le row N Y W).trans hr)
      have hfactor : |switchMinimizer row N Y W| / B + ρ⁻¹ ≤ M := by
        have hτ' := div_le_div_of_nonneg_right hτ hB.le
        have he : 2 * B / ‖W‖ / B = 2 / ‖W‖ := by field_simp
        rw [he] at hτ'
        exact add_le_add_left hτ' _
      have hK : ‖rieszKernel α Y‖ ≤ ‖Y‖ ^ (-α) := by
        by_cases hY0 : Y = 0
        · subst Y
          rw [rieszKernel_zero, norm_zero]
          exact Real.rpow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) (-α)
        · exact (norm_rieszKernel α hY0).le
      rw [mul_comm M]
      exact mul_le_mul hK hfactor (by positivity) (by positivity)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul M)
        (ae_of_all _ fun Y => mul_nonneg hM (Real.rpow_nonneg (norm_nonneg Y) _)),
        integral_const_mul, CoulombCutoff.integral_rpow_norm_ball (s := α) hα (by positivity)]

end RieszChaos.ProofsB
