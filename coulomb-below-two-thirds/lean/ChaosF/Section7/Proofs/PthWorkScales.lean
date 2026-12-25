module

public import ChaosF.Section6.Proofs.PairCapScales

@[expose] public section

namespace ChaosF.Proofs
open ChaosF.S6

/-- The launch errors in the projected velocity are small on the fine work scale. -/
theorem pth_work_scales (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
    2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 32 ∧
    2 * Real.exp (max 1 Cf) * (scRf N / scTau N) ≤ scBf N / 2 ∧
    4 * scRf N ≤ scBf N := by
  let A := max 1 Cf
  let B := Real.exp A
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨N₁, h₁⟩ := cap_small_power (10194 * eta) (1 / (128 * A))
    (by norm_num [eta]) (by positivity)
  obtain ⟨N₂, h₂⟩ := cap_small_power (311725 * eta) (1 / 128)
    (by norm_num [eta]) (by norm_num)
  obtain ⟨N₃, h₃⟩ := cap_small_power (311725 * eta) (1 / (4 * B))
    (by norm_num [eta]) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro N hN hn
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnp : (0 : ℝ) < N := zero_lt_one.trans_le hn₁
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hnp _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hnp _
  have hτ₁ : scTau N ≤ 1 := by
    unfold scTau powScale
    rw [← Real.rpow_zero (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hτB : scTau N / scBf N = (N : ℝ) ^ (-(10194*eta)) := by
    unfold scTau scBf powScale
    rw [← Real.rpow_sub hnp]
    congr 1
    push_cast
    ring
  have hRB : scRf N / scTau N / scBf N = (N : ℝ) ^ (-(311725*eta)) := by
    unfold scRf scTau scBf powScale
    rw [← Real.rpow_sub hnp, ← Real.rpow_sub hnp]
    congr 1
    push_cast
    ring
  have hτB' := (div_le_iff₀ hb).mp (hτB ▸ h₁ N (by omega))
  have hRB' := (div_le_iff₀ hb).mp (hRB ▸ h₂ N (by omega))
  have hRB'' := (div_le_iff₀ hb).mp (hRB ▸ h₃ N (by omega))
  have hCf : 2 * Cf * scTau N ≤ scBf N / 64 := by
    calc
      _ ≤ 2 * A * scTau N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hτ.le
      _ ≤ 2 * A * ((1 / (128 * A)) * scBf N) := mul_le_mul_of_nonneg_left hτB' (by positivity)
      _ = _ := by field_simp [hA.ne']; norm_num
  have hE : 2 * B * (scRf N / scTau N) ≤ scBf N / 2 := by
    calc
      _ ≤ 2 * B * ((1 / (4 * B)) * scBf N) := mul_le_mul_of_nonneg_left hRB'' (by positivity)
      _ = _ := by field_simp [hB.ne']; norm_num
  have hRf : scRf N ≤ 1 / 128 * scBf N := by
    have h := mul_le_mul_of_nonneg_right hRB' hτ.le
    rw [div_mul_cancel₀ _ hτ.ne'] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hτ₁)
  exact ⟨by linarith only [hCf, hRB'], hE, by linarith only [hRf, hb.le]⟩

/-- The short-flow growth factor applied to the two displacements stays below half the speed cutoff. -/
theorem pth_work_early_of_scale (Cf : ℝ) {N : ℕ} (hN : 2 ≤ N) {x y c' : ℝ}
    (hscale : 2 * Real.exp (max 1 Cf) * (scRf N / scTau N) ≤ scBf N / 2)
    (h : scTau N * x ≤ c' * scRf N ∧ scTau N * y ≤ c' * scRf N) (hc : c' ≤ 1) :
    Real.exp (max 1 Cf) * (x+y) ≤ scBf N / 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hxc : x ≤ scRf N / scTau N := (le_div_iff₀ hτ).mpr
    (by rw [mul_comm]; exact h.1.trans (mul_le_of_le_one_left hR.le hc))
  have hyc : y ≤ scRf N / scTau N := (le_div_iff₀ hτ).mpr
    (by rw [mul_comm]; exact h.2.trans (mul_le_of_le_one_left hR.le hc))
  calc
    _ ≤ Real.exp (max 1 Cf) * (scRf N / scTau N + scRf N / scTau N) :=
      mul_le_mul_of_nonneg_left (add_le_add hxc hyc) (Real.exp_pos _).le
    _ = 2 * Real.exp (max 1 Cf) * (scRf N / scTau N) := by ring
    _ ≤ _ := hscale

/-- Use the same large-`N` threshold as the work scales to control the early displacement. -/
theorem pth_work_early (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ x y c' : ℝ,
    (scTau N * x ≤ c' * scRf N ∧ scTau N * y ≤ c' * scRf N) → c' ≤ 1 →
    Real.exp (max 1 Cf) * (x+y) ≤ scBf N / 2 := by
  obtain ⟨N₀, hN₀⟩ := pth_work_scales Cf
  exact ⟨N₀, fun N hN hn _ _ _ h hc => pth_work_early_of_scale Cf hn (hN₀ N hN hn).2.1 h hc⟩

end ChaosF.Proofs
