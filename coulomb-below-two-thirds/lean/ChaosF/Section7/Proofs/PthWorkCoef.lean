module

public import ChaosF.Section6.Proofs.FrozenMeanSwitch

/-! # Comparing the switched score coefficients in the work estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S6

theorem pth_work_coef (P : Prof) (hP : P.Ok) (Cf : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ {b x y δ : ℝ} {X Y : Pos}, 0 < b → b / 2 ≤ y →
      |x - y| ≤ Real.exp (max 1 Cf) * δ → |x - y| ≤ b / 2 →
      ‖Y‖ ≤ 4 * |Cf| * y → ‖X - Y‖ ≤ |Cf| * Real.exp (max 1 Cf) * δ →
      ‖P.ω (y / b) • Y‖ ≤ H * y ∧
      ‖P.ω (x / b) • X - P.ω (y / b) • Y‖ ≤ H * δ := by
  obtain ⟨L, hLip⟩ := frozen_speed_switch_lip P hP
  let M := Real.exp (max 1 Cf)
  let D := |Cf| * M
  let H := 1 + 4 * |Cf| + (D + 12 * |Cf| * (L : ℝ) * M)
  have hH : 0 < H := by unfold H D M; positivity
  have hH₁ : 4 * |Cf| ≤ H := by
    have hnon : 0 ≤ D + 12 * |Cf| * (L : ℝ) * M := by unfold D M; positivity
    unfold H
    linarith
  have hH₂ : D + 12 * |Cf| * (L : ℝ) * M ≤ H := by
    unfold H
    linarith [abs_nonneg Cf]
  refine ⟨H, hH, ?_⟩
  intro b x y δ X Y hb hy hxy hxy' hY hX
  have hy₀ : 0 ≤ y := (by positivity : 0 ≤ b / 2).trans hy
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hxy) (Real.exp_pos _)
  have hD : 0 ≤ D := by unfold D M; positivity
  refine ⟨?_, ?_⟩
  · obtain ⟨hω, hω₁⟩ := hP.ω.2.1 (y / b)
    rw [norm_smul, Real.norm_of_nonneg hω]
    exact (mul_le_of_le_one_left (norm_nonneg _) hω₁).trans
      (hY.trans (mul_le_mul_of_nonneg_right hH₁ hy₀))
  by_cases hbig : 3 * b ≤ y
  · have hx : 2 ≤ x / b := (le_div_iff₀ hb).mpr (by linarith [(abs_le.mp hxy').1])
    have hy' : 2 ≤ y / b := (le_div_iff₀ hb).mpr (by linarith)
    rw [hP.ω.2.2.2 _ hx, hP.ω.2.2.2 _ hy', one_smul, one_smul]
    have hDH : D ≤ H := by
      exact (le_add_of_nonneg_right (by unfold M; positivity)).trans hH₂
    exact hX.trans (mul_le_mul_of_nonneg_right hDH hδ)
  · have hY' : ‖Y‖ ≤ 12 * |Cf| * b := by
      refine hY.trans ((mul_le_mul_of_nonneg_left (le_of_not_ge hbig)
        (by positivity : 0 ≤ 4 * |Cf|)).trans_eq ?_)
      ring
    have hdω : |P.ω (x / b) - P.ω (y / b)| ≤ (L : ℝ) * (M * δ / b) := by
      have hd := hLip.dist_le_mul (x / b) (y / b)
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hb] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxy hb.le) L.coe_nonneg)
    obtain ⟨hω, hω₁⟩ := hP.ω.2.1 (x / b)
    have hcmp := frozen_switch_score_compare _ _ X Y _ (D * δ) _ hω hω₁ hdω hX hY'
      (by unfold M; positivity)
    refine hcmp.trans ?_
    calc
      _ = (D + 12 * |Cf| * (L : ℝ) * M) * δ := by
        field_simp [hb.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hH₂ hδ

end ChaosF.Proofs
