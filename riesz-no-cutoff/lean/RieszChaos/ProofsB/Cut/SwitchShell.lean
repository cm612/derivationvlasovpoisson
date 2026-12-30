module

public import RieszChaos.ProofsB.Cut.SwitchGeom

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- Force-weighted volume of one outer annulus in the switch support. -/
theorem cut_switch_outer_shell {α : ℝ} (hα : 0 ≤ α) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {W : Pos} (hW : W ≠ 0) {r : ℝ}
    (hr : 0 < r) (hBr : predictionRadius row N (signB row N) W ≤ r) :
    let B := predictionRadius row N (signB row N) W
    let ρ := predictionRho row N (signB row N) W
    let A := {Y : Pos | ‖Y‖ ∈ Icc r (2 * r) ∧ switchMinimum row N Y W ≤ 8}
    (∫⁻ Y in A, ENNReal.ofReal
        (‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹))) ≤
      ENNReal.ofReal ((16200 * B ^ 2 * r) *
        (r ^ (-α) * ((2 * r / ‖W‖) / B + ρ⁻¹))) := by
  intro B ρ A
  change B ≤ r at hBr
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hρ : 0 < ρ := predictionRho_pos row N (signB row N) W
    (predictionTheta_pos row hN (swi_signB_pos row hN))
  have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hmc : Continuous (fun Y : Pos => switchMinimum row N Y W) :=
    (swi_minimum_comp_contDiff row hN (contDiff_id.prodMk contDiff_const)).continuous
  have hA : MeasurableSet A :=
    (measurable_norm measurableSet_Icc).inter (hmc.measurable measurableSet_Iic)
  let S := {Y : Pos | ‖Y‖ ≤ 2 * r ∧ switchMinimum row N Y W ≤ 8}
  have hSub : A ⊆ S := fun _ h => ⟨h.1.2, h.2⟩
  have hSfin : volume S ≠ ⊤ := by
    apply ne_of_lt
    refine (measure_mono (t := Metric.closedBall (0 : Pos) (2 * r)) ?_).trans_lt
      measure_closedBall_lt_top
    intro Y hY
    simpa [Metric.mem_closedBall, dist_zero_right] using hY.1
  have hAfin : volume A ≠ ⊤ := ((measure_mono hSub).trans_lt (lt_top_iff_ne_top.mpr hSfin)).ne
  have hvol : volume.real A ≤ 16200 * B ^ 2 * r := by
    calc
      _ ≤ volume.real S := measureReal_mono hSub hSfin
      _ ≤ 5400 * B ^ 2 * (B + 2 * r) := cut_switch_shell_volume row hN W (by positivity)
      _ ≤ 5400 * B ^ 2 * (3 * r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  let H := r ^ (-α) * ((2 * r / ‖W‖) / B + ρ⁻¹)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hpt (Y : Pos) (hY : Y ∈ A) :
      ‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹) ≤ H := by
    have hYn : 0 < ‖Y‖ := hr.trans_le hY.1.1
    have hτ := (le_div_iff₀ hWn).mpr
      ((cut_switchMinimizer_mul_norm_le row N Y W).trans hY.1.2)
    rw [norm_rieszKernel α (norm_pos_iff.mp hYn)]
    dsimp [H]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr hY.1.1 (neg_nonpos.mpr hα))
      (add_le_add_left (div_le_div_of_nonneg_right hτ hB.le) _)
      (by positivity) (by positivity)
  calc
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal H := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with Y hY
      exact ENNReal.ofReal_le_ofReal (hpt Y hY)
    _ = ENNReal.ofReal (volume.real A * H) := by
      rw [setLIntegral_const, measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hAfin, mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hvol hH)

end RieszChaos.ProofsB
