module

public import RieszChaos.ProofsB.SoftReverse.Sdk2B

/-! # Item (7): the time integral of `sdyB` (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- `|∫_s^t b_u(z,z') du| ≤ C'/d` and `≤ C' |t-s|/d²`, uniformly in the profile and in `d`. -/
theorem sdk_B_time (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
        |∫ u in s..t, sdyB χ d g Φ u z z'| ≤ C' / d ∧
          |∫ u in s..t, sdyB χ d g Φ u z z'| ≤ C' * |t - s| / d ^ 2 := by
  obtain ⟨KB, hKB0, hB⟩ := sdk_B_bound C
  have hmax0 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right C 1)
  refine ⟨23 * max C 1 * KB + 2 * KB, add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hmax0) hKB0)
    (mul_nonneg (by norm_num) hKB0), ?_⟩
  intro d T χ g Φ hD s hs t ht z z'
  have hd := hD.d_pos
  have hBK : ∀ u ∈ softTimeInterval T, ∀ z z' : Phase, |sdyB χ d g Φ u z z'| ≤
      KB * (min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') + 1) :=
    fun u hu z z' => hB d T χ g Φ hD u hu z z'
  have hCm : C ≤ max C 1 := le_max_left C 1
  have hA1 : 23 * C * KB ≤ 23 * max C 1 * KB + 2 * KB := by
    have := mul_le_mul_of_nonneg_right hCm hKB0
    linarith
  have hqx : ∀ x : ℝ, 0 ≤ x → KB * (2 * (1 / d ^ 2)) * x ≤
      (23 * max C 1 * KB + 2 * KB) * x / d ^ 2 := by
    intro x hx
    have e1 : KB * (2 * (1 / d ^ 2)) * x = (2 * KB) * (x / d ^ 2) := by ring
    have e2 : (23 * max C 1 * KB + 2 * KB) * x / d ^ 2 =
        (23 * max C 1 * KB + 2 * KB) * (x / d ^ 2) := by ring
    have h2K : 2 * KB ≤ 23 * max C 1 * KB + 2 * KB := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 23) hmax0) hKB0
      linarith
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h2K (div_nonneg hx (sq_nonneg d))
  rcases le_total s t with hst | hst
  · obtain ⟨h1, h2⟩ := sdk2_B_le hD hs ht hst hKB0 hBK z z'
    exact ⟨h1.trans (div_le_div_of_nonneg_right hA1 hd.le),
      h2.trans (hqx _ (abs_nonneg _))⟩
  · obtain ⟨h1, h2⟩ := sdk2_B_le hD ht hs hst hKB0 hBK z z'
    rw [intervalIntegral.integral_symm t s, abs_neg]
    refine ⟨h1.trans (div_le_div_of_nonneg_right hA1 hd.le), ?_⟩
    rw [abs_sub_comm] at h2
    exact h2.trans (hqx _ (abs_nonneg _))

end RieszChaos.ProofsB
