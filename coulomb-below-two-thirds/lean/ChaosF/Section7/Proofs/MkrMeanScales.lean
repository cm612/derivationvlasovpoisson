module

public import ChaosF.Section7.Proofs.MkrMeanGate
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section6.Proofs.NotCandidate

/-! The scale facts used for the marker mean. -/

@[expose] public section

namespace ChaosF.S7

open S6 ChaosF.Proofs

theorem mkr_mean_pow_le (c : ℝ) (hc : 0 ≤ c) (a b : ℤ) (hab : a < b) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N → c * powScale a N ≤ powScale b N := by
  have hd : (0:ℝ) < ((b:ℝ) - a) * eta := by
    have : (a:ℝ) < b := by exact_mod_cast hab
    exact mul_pos (by linarith only [this]) (by norm_num [eta])
  obtain ⟨N₀, h⟩ := cap_small_power (((b:ℝ) - a) * eta) (1 / (c + 1)) hd (by positivity)
  refine ⟨N₀, fun N hN hN1 => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have he : powScale a N = (N:ℝ) ^ (-(((b:ℝ) - a) * eta)) * powScale b N := by
    unfold powScale
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have h1 : c * (N:ℝ) ^ (-(((b:ℝ) - a) * eta)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (h N hN) hc).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith only []
  rw [he, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hN0.le _) h1

theorem mkr_pow_mul (a b : ℤ) (N : ℕ) (hN : 1 ≤ N) : powScale a N * powScale b N = powScale (a + b) N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  unfold powScale
  rw [← Real.rpow_add hN0]
  congr 1
  push_cast
  ring

theorem mkr_pow_pow (a : ℤ) (k : ℕ) (N : ℕ) : powScale a N ^ k = powScale (a * k) N := by
  unfold powScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  push_cast
  ring

theorem mkr_pow_pos (a : ℤ) (N : ℕ) (hN : 1 ≤ N) : 0 < powScale a N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  exact Real.rpow_pos_of_pos hN0 _

theorem mkr_scales (Cf K c : ℝ) (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → MkrScales Cf K N ∧ 0 < scTau N ∧ 4 * scRf N ≤ 2 * scYf N ∧
      4 * scRf N ≤ 2 * scYv N ∧ 4 * scRf N ≤ 2 * scUv N ∧ scYv N ≤ scUv N ∧ scTau N ≤ c ∧ scRf N ≤ c ∧
      scBf N ≤ 1 := by
  have h18 : 0 ≤ 18 * Cf := mul_nonneg (by norm_num) hCf
  have h2K : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  obtain ⟨n1, h1⟩ := nc_small_scales Cf
  obtain ⟨n2, h2⟩ := mkr_mean_pow_le 2 (by norm_num) (-501919) (-315000) (by norm_num)
  obtain ⟨n3, h3⟩ := mkr_mean_pow_le 2 (by norm_num) (-501919) (-281000) (by norm_num)
  obtain ⟨n4, h4⟩ := mkr_mean_pow_le 2 (by norm_num) (-501919) (-10000) (by norm_num)
  obtain ⟨n5, h5⟩ := mkr_mean_pow_le (18 * Cf) h18 (-501919 + -100194) (-10000) (by norm_num)
  obtain ⟨n6, h6⟩ := mkr_mean_pow_le (18 * Cf) h18 (-281000 + -100194) (-10000) (by norm_num)
  obtain ⟨n7, h7⟩ := mkr_mean_pow_le (2 * K) h2K (-501919) 0 (by norm_num)
  obtain ⟨n8, h8⟩ := mkr_mean_pow_le c⁻¹ hci (-100194) 0 (by norm_num)
  obtain ⟨n9, h9⟩ := mkr_mean_pow_le c⁻¹ hci (-501919) 0 (by norm_num)
  obtain ⟨n10, h10⟩ := mkr_mean_pow_le 1 zero_le_one (-100194) 0 (by norm_num)
  refine ⟨max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 (max n8 (max n9 n10)))))))), ?_⟩
  intro N hN hN2
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hR : scRf N = powScale (-501919) N := rfl
  have hτ : scTau N = powScale (-100194) N := rfl
  have hU : scUv N = powScale (-10000) N := rfl
  have hYv : scYv N = powScale (-281000) N := rfl
  have hYf : scYf N = powScale (-315000) N := rfl
  have h0 : powScale 0 N = 1 := by unfold powScale; simp
  have hmono : ∀ a b : ℤ, a ≤ b → powScale a N ≤ powScale b N := by
    intro a b hab
    unfold powScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by norm_num [eta]))
  have pos := fun a => mkr_pow_pos a N hN1
  have r2 := h2 N m2 hN1
  have r3 := h3 N m3 hN1
  have r4 := h4 N m4 hN1
  have r5 := h5 N m5 hN1
  have r6 := h6 N m6 hN1
  have r7 := h7 N m7 hN1
  have r8 := h8 N m8 hN1
  have r9 := h9 N m9 hN1
  have r10 := h10 N m10 hN1
  rw [h0] at r7 r8 r9 r10
  have hτ1 : scTau N ≤ 1 := by rw [hτ]; simpa using r10
  have hτc : scTau N ≤ c := by
    have := (inv_mul_le_iff₀ hc).mp r8
    rw [hτ]; simpa using this
  have hRc : scRf N ≤ c := by
    have := (inv_mul_le_iff₀ hc).mp r9
    rw [hR]; simpa using this
  have hτ0 : 0 < scTau N := by rw [hτ]; exact pos _
  have hR0 : 0 < scRf N := by rw [hR]; exact pos _
  have hRY : scRf N ≤ scYf N ∧ scRf N ≤ scYv N := by
    rw [hR, hYf, hYv]; exact ⟨hmono _ _ (by norm_num), hmono _ _ (by norm_num)⟩
  have hb : scBf N ≤ 1 := by
    have : scBf N = powScale (-90000) N := rfl
    rw [this, ← h0]; exact hmono _ _ (by norm_num)
  have h4R : ∀ Y : ℝ, 2 * powScale (-501919) N ≤ Y → 4 * scRf N ≤ 2 * Y := by
    intro Y hY
    rw [hR]; linarith only [hY]
  refine ⟨⟨hR0, hτ0.le, hτ1, (h1 N m1).1, ?_, ?_, ?_, ?_, hRY.1, hRY.2, ?_, ?_, ?_⟩, hτ0,
    h4R _ (hYf ▸ r2), h4R _ (hYv ▸ r3), h4R _ (hU ▸ r4), ?_, hτc, hRc, hb⟩
  · rw [hτ, hR, mkr_pow_pow]; exact hmono _ _ (by norm_num)
  · rw [hU]; exact pos _
  · rw [hYv, hτ, hR, hU, mkr_pow_pow, mkr_pow_mul _ _ N hN1, mkr_pow_mul _ _ N hN1]
    exact hmono _ _ (by norm_num)
  · rw [hYv, hτ, hU, mkr_pow_mul _ _ N hN1]; exact hmono _ _ (by norm_num)
  · rw [hR, hτ, hU, mkr_pow_mul _ _ N hN1]; exact r5
  · rw [hYv, hτ, hU, mkr_pow_mul _ _ N hN1]; exact r6
  · rw [hR]; exact r7
  · rw [hYv, hU]; exact hmono _ _ (by norm_num)

end ChaosF.S7
