module

public import RieszChaos.ProofsB.Cut.SwitchDyadic

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal BigOperators

/-- The force-weighted spatial slice, with its logarithmic number of
outer annuli and a cutoff radius at most one. -/
theorem cut_switch_spatial_weight {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {W : Pos} (hW : W ≠ 0)
    (hshort : 3 * predictionRadius row N (signB row N) W +
      3 * signm row N * ‖W‖ ≤ 1 / 2) :
    let B := predictionRadius row N (signB row N) W
    let ρ := predictionRho row N (signB row N) W
    let L := 3 * B + 3 * signm row N * ‖W‖
    (∫⁻ Y in {Y : Pos | switchMinimum row N Y W ≤ 8}, ENNReal.ofReal
      (‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹))) ≤
      ENNReal.ofReal (32400 * B * (‖W‖⁻¹ + ρ⁻¹) * (2 + Real.logb 2 (L / B))) := by
  intro B ρ L
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hm : 0 < signm row N := swi_m_pos row hN
  have hρ : 0 < ρ := predictionRho_pos row N (signB row N) W
    (predictionTheta_pos row hN (swi_signB_pos row hN))
  have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hL₃ : 3 * B ≤ L := le_add_of_nonneg_right (by positivity)
  change L ≤ 1 / 2 at hshort
  have hB1 : B ≤ 1 := by linarith
  obtain ⟨n, hn, hn₁, hnlog⟩ := cut_switch_dyadic_count hB (show B ≤ L by linarith)
  let F (Y : Pos) := ENNReal.ofReal
    (‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹))
  let R (k : ℕ) := (2 : ℝ) ^ (k + 1) * B
  let G := {Y : Pos | ‖Y‖ < R n ∧ switchMinimum row N Y W ≤ 8}
  have hG : {Y : Pos | switchMinimum row N Y W ≤ 8} ⊆ G := by
    intro Y hY
    obtain ⟨hτ, he⟩ := switchMinimum_le_eight_geometry hN hY
    change ‖Y + switchMinimizer row N Y W • W‖ ≤ 3 * B at he
    refine ⟨lt_of_le_of_lt ?_ hn, hY⟩
    calc
      ‖Y‖ = ‖(Y + switchMinimizer row N Y W • W) - switchMinimizer row N Y W • W‖ := by
        rw [add_sub_cancel_right]
      _ ≤ ‖Y + switchMinimizer row N Y W • W‖ + ‖switchMinimizer row N Y W • W‖ :=
        norm_sub_le _ _
      _ ≤ L := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add he (mul_le_mul_of_nonneg_right hτ hWn.le)
  let P := 32400 * B * (‖W‖⁻¹ + ρ⁻¹)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hnear : (2 / ‖W‖ + ρ⁻¹) * (4 * Real.pi * (2 * B) ^ (3 - α) / (3 - α)) ≤ P := by
    have hb : (2 * B) ^ (3 - α) ≤ 2 * B := by
      conv_rhs => rw [← Real.rpow_one (2 * B)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
    have he : 4 * Real.pi * (2 * B) ^ (3 - α) / (3 - α) ≤ 32 * B := by
      apply (div_le_iff₀ (by linarith : 0 < 3 - α)).mpr
      have h := mul_le_mul hb Real.pi_le_four (by positivity) (by positivity [Real.pi_pos])
      nlinarith [mul_nonneg hB.le (show 0 ≤ 2 - α by linarith)]
    have hf : 2 / ‖W‖ + ρ⁻¹ ≤ 2 * (‖W‖⁻¹ + ρ⁻¹) := by
      rw [div_eq_mul_inv]
      linarith [inv_nonneg.mpr hρ.le]
    have he0 : 0 ≤ 4 * Real.pi * (2 * B) ^ (3 - α) / (3 - α) :=
      div_nonneg (by positivity [Real.pi_pos]) (by linarith)
    refine (mul_le_mul hf he he0 (by positivity)).trans ?_
    dsimp [P]
    nlinarith [mul_nonneg hB.le (add_nonneg (inv_nonneg.mpr hWn.le) (inv_nonneg.mpr hρ.le))]
  have houter (k : ℕ) (hk : k ∈ Finset.range n) :
      (16200 * B ^ 2 * R k) * ((R k) ^ (-α) * ((2 * R k / ‖W‖) / B + ρ⁻¹)) ≤ P := by
    have hR : B ≤ R k :=
      le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    have hR1 : R k ≤ 1 := by
      calc
        _ ≤ (2 : ℝ) ^ n * B := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) hB.le
        _ ≤ 2 * L := hn₁
        _ ≤ 1 := by linarith
    simpa only [mul_one, P] using cut_switch_shell_power hα1 hα2 hB hB1 hR hR1 le_rfl hWn hρ
  refine (lintegral_mono_set (f := F) hG).trans ((cut_switch_sum (le_trans zero_le_one hα1)
    (by linarith) row hN hW n).trans ?_)
  refine (add_le_add (ENNReal.ofReal_le_ofReal hnear)
    (Finset.sum_le_sum fun k hk => ENNReal.ofReal_le_ofReal (houter k hk))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)), ← ENNReal.ofReal_add hP (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = P * ((n : ℝ) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hP

end RieszChaos.ProofsB
