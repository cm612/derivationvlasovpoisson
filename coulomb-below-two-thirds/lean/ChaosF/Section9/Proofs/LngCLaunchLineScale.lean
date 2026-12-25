module

public import ChaosF.Section9.Proofs.LngASlowMass

/-! Exact scale inequalities for the launch-position tube used in the centre test. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

/-- The rounded straight-flight tube has an admissible radius and bounded launch mass. -/
theorem lngC_line_scale (C Cf : ℝ) (_hC : 0 < C) (_hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      let H := sc xT N
      let V := sc (-7 / 100) N
      let r := sc (-31 / 100) N
      let ε := sc (-1) N
      r ≤ H * V ∧ (N : ℝ) * (C * V ^ 3 * (H * V) * r ^ 2) ≤ 1 ∧
        ∀ P : Pm, P.κ ≤ 1 / 100000 → P.Lv N * sc xVd N + ε ≤ V ∧
          P.Lv N * sc (xT + xD) N + 8 * Cf * H ^ 2 + ε + 2 * H * ε ≤ r := by
  obtain ⟨N₀, hN₀⟩ := sp_absorb (max C (max 8 (32 * Cf))) (1 / 1000) (by norm_num)
  refine ⟨N₀, fun N hlarge hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have habs : max C (max 8 (32 * Cf)) ≤ sc (1 / 1000) N := hN₀ N hlarge
  have hCabs : C ≤ sc (1 / 1000) N := (le_max_left _ _).trans habs
  have h8 : 8 ≤ sc (1 / 1000) N := (le_max_left _ _).trans ((le_max_right _ _).trans habs)
  have hcfabs : 32 * Cf ≤ sc (1 / 1000) N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans habs)
  have hfit {c a b : ℝ} (hc : c ≤ sc (1 / 1000) N) (hab : 1 / 1000 + a ≤ b) :
      c * sc a N ≤ sc b N := by
    refine (mul_le_mul_of_nonneg_right hc (gt_sc_pos a N hN1).le).trans ?_
    rw [← gt_sc_add _ _ N hN1]
    exact gt_sc_le _ _ N hN1 hab
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← gt_sc_add _ _ N hN1]
    exact gt_sc_le _ _ N hN1 (by norm_num [xT, eta])
  · have hsc1 : (N : ℝ) = sc 1 N := (Real.rpow_one _).symm
    have hV3 : sc (-7 / 100) N ^ 3 = sc (-21 / 100) N := by
      rw [pow_succ, pow_two, ← gt_sc_add _ _ N hN1, ← gt_sc_add _ _ N hN1]
      congr 1
      ring
    have hr2 : sc (-31 / 100) N ^ 2 = sc (-62 / 100) N := by
      rw [pow_two, ← gt_sc_add _ _ N hN1]
      congr 1
      ring
    calc
      _ = C * (((N : ℝ) * sc (-7 / 100) N ^ 3) * (sc xT N * sc (-7 / 100) N) *
          sc (-31 / 100) N ^ 2) := by ring
      _ = C * sc (1 + (-21 / 100) + (xT + (-7 / 100)) + (-62 / 100)) N := by
        rw [hsc1, hV3, hr2, ← gt_sc_add xT _ N hN1]
        simp only [gt_sc_add, hN1]
      _ ≤ sc 0 N := hfit hCabs (by norm_num [xT, eta])
      _ = 1 := Real.rpow_zero _
  · intro P hk
    have hLv : P.Lv N ≤ sc (10 * eta) N := gt_sc_le _ _ N hN1 (by norm_num [eta]; linarith)
    have hlv (a : ℝ) : P.Lv N * sc a N ≤ sc (10 * eta + a) N := by
      rw [gt_sc_add _ _ N hN1]
      exact mul_le_mul_of_nonneg_right hLv (gt_sc_pos _ N hN1).le
    have h₂ : (2 : ℝ) ≤ sc (1 / 1000) N := (by norm_num : (2 : ℝ) ≤ 8).trans h8
    have h₄ : (4 : ℝ) ≤ sc (1 / 1000) N := (by norm_num : (4 : ℝ) ≤ 8).trans h8
    have hV₁ : 2 * (P.Lv N * sc xVd N) ≤ sc (-7 / 100) N :=
      (mul_le_mul_of_nonneg_left (hlv xVd) (by norm_num)).trans
        (hfit h₂ (by norm_num [xVd, eta]))
    have hV₂ : 2 * sc (-1) N ≤ sc (-7 / 100) N := hfit h₂ (by norm_num)
    have hr₁ : 4 * (P.Lv N * sc (xT + xD) N) ≤ sc (-31 / 100) N :=
      (mul_le_mul_of_nonneg_left (hlv (xT + xD)) (by norm_num)).trans
        (hfit h₄ (by norm_num [xT, xD, eta]))
    have hr₂ : 4 * (8 * Cf * sc xT N ^ 2) ≤ sc (-31 / 100) N := by
      rw [show 4 * (8 * Cf * sc xT N ^ 2) = (32 * Cf) * sc xT N ^ 2 by ring,
        pow_two, ← gt_sc_add _ _ N hN1]
      exact hfit hcfabs (by norm_num [xT, eta])
    have hr₃ : 4 * sc (-1) N ≤ sc (-31 / 100) N := hfit h₄ (by norm_num)
    have hr₄ : 4 * (2 * sc xT N * sc (-1) N) ≤ sc (-31 / 100) N := by
      rw [show 4 * (2 * sc xT N * sc (-1) N) = 8 * (sc xT N * sc (-1) N) by ring,
        ← gt_sc_add _ _ N hN1]
      exact hfit h8 (by norm_num [xT, eta])
    exact ⟨by linarith only [hV₁, hV₂], by linarith only [hr₁, hr₂, hr₃, hr₄]⟩

end ChaosF.Proofs
