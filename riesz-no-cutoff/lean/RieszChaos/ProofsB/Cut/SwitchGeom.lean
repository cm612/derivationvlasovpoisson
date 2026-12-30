module

public import RieszChaos.ProofsB.SwiGradC
public import RieszChaos.ProofsB.Sign.SignSwitchGeom

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace

/-- At any relative speed the displacement of the minimizer is bounded by
the initial separation. -/
theorem cut_switchMinimizer_mul_norm_le (row : ScalesRow) (N : ℕ) (Y W : Pos) :
    |switchMinimizer row N Y W| * ‖W‖ ≤ ‖Y‖ := by
  by_cases hw : W = 0
  · simp [hw]
  have hs : 0 < ‖W‖ := norm_pos_iff.mpr hw
  let a := predictionRadius row N (signB row N) W ^ 2 / signm row N ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : 0 < ‖W‖ ^ 2 + a := by positivity
  unfold switchMinimizer
  rw [abs_div, abs_neg]
  change |⟪Y, W⟫_ℝ| / |‖W‖ ^ 2 + a| * ‖W‖ ≤ _
  rw [abs_of_pos hd, div_mul_eq_mul_div, div_le_iff₀ hd]
  calc
    _ ≤ (‖Y‖ * ‖W‖) * ‖W‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hs.le
    _ = ‖Y‖ * ‖W‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) (norm_nonneg _)

/-- Clipping the switch support by a ball of radius `r` gives the shell
volume bound used for the force-weighted mean. -/
theorem cut_switch_shell_volume (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (W : Pos) {r : ℝ} (hr : 0 ≤ r) :
    let B := predictionRadius row N (signB row N) W
    volume.real {Y : Pos | ‖Y‖ ≤ r ∧ switchMinimum row N Y W ≤ 8} ≤
      5400 * B ^ 2 * (B + r) := by
  intro B
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  let S := {Y : Pos | ‖Y‖ ≤ r ∧ switchMinimum row N Y W ≤ 8}
  let τmax := r / ‖W‖
  let U := {Y : Pos | ∃ τ ∈ Icc (-τmax) τmax, ‖Y + τ • W‖ ≤ 3 * B}
  have hτmax : 0 ≤ τmax := div_nonneg hr (norm_nonneg _)
  have hsub : S ⊆ U := by
    intro Y hY
    have h : ‖Y‖ ≤ r ∧ switchMinimum row N Y W ≤ 8 := hY
    have he := (switchMinimum_le_eight_geometry hN h.2).2
    let τ := switchMinimizer row N Y W
    have hτ : |τ| ≤ τmax := by
      by_cases hW : W = 0
      · simp [τ, τmax, hW, switchMinimizer]
      · exact (le_div_iff₀ (norm_pos_iff.mpr hW)).mpr
          ((cut_switchMinimizer_mul_norm_le row N Y W).trans h.1)
    exact ⟨τ, abs_le.mp hτ, he⟩
  have hU : U ⊆ Metric.closedBall (0 : Pos) (3 * B + τmax * ‖W‖) := by
    intro Y hY
    obtain ⟨τ, hτ, he⟩ := hY
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖Y‖ = ‖(Y + τ • W) - τ • W‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖Y + τ • W‖ + ‖τ • W‖ := norm_sub_le _ _
      _ ≤ 3 * B + τmax * ‖W‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add he (mul_le_mul_of_nonneg_right (abs_le.mpr hτ) (norm_nonneg _))
  have hfin : volume U ≠ ⊤ := ((measure_mono hU).trans_lt measure_closedBall_lt_top).ne
  have hτmul : τmax * ‖W‖ ≤ r := by
    by_cases hw : W = 0
    · simp [hw, hr]
    · dsimp [τmax]
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
  change volume.real S ≤ 5400 * B ^ 2 * (B + r)
  calc
    _ ≤ volume.real U := measureReal_mono hsub hfin
    _ ≤ 200 * (3 * B) ^ 2 * (3 * B + τmax * ‖W‖) :=
      tube_volume_real_le W (by positivity) hτmax
    _ ≤ 200 * (3 * B) ^ 2 * (3 * B + 3 * r) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (hτmul.trans (show r ≤ 3 * r by linarith)) (3 * B)) (by positivity)
    _ = _ := by ring

end RieszChaos.ProofsB
