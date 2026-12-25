module

public import ChaosF.Section7.Proofs.OutGroupInputs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.PeSec

/-! # Speed and diameter scales for the regular group covers -/

@[expose] public section

namespace ChaosF.Proofs

/-- On sufficiently large blocks, the speed bound is logarithmic and the
diameter bound from the launch box fits in the polynomial tube parameter. -/
theorem out_group_radius (Cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      let V := logScale N ^ 2 + 4 * S3.sc S3.eds N + 2 * Cf * S3.sc S3.eH N
      0 ≤ V ∧ 1 + V ≤ (6 + 2 * Cf) * logScale N ^ 2 ∧ (3 : ℝ) ≤ (N : ℝ) ^ 6 ∧
        ∀ t : ℝ, t ≤ 2 * S3.sc S3.eH N → 2 * ((N : ℝ) ^ 2 + V * t) ≤ (N : ℝ) ^ 3 := by
  obtain ⟨N₀, hsmall⟩ := pth_log_small (6 + 2 * Cf) 2 2 (by norm_num)
  refine ⟨max 4 N₀, ?_⟩
  intro N hN hN2 V
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast (le_trans (le_max_left _ _) hN : 4 ≤ N)
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hs : S3.sc S3.eds N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [S3.eds, eta])
  have hH : S3.sc S3.eH N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [S3.eH, eta])
  have hV : 0 ≤ V := by dsimp [V]; unfold S3.sc; positivity
  have hlog : 1 ≤ logScale N ^ 2 := one_le_pow₀ (pe_one_le_L hN2)
  have hVlog : 1 + V ≤ (6 + 2 * Cf) * logScale N ^ 2 := by
    dsimp [V]
    have hC : 2 * Cf * S3.sc S3.eH N ≤ 2 * Cf := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 2 * Cf)
    have hC' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 5 + 2 * Cf by positivity)
    nlinarith
  have hpow : (3 : ℝ) ≤ (N : ℝ) ^ 6 :=
    (by norm_num : (3 : ℝ) ≤ 4 ^ 6).trans (pow_le_pow_left₀ (by norm_num) hn _)
  refine ⟨hV, hVlog, hpow, ?_⟩
  intro t ht
  have hNpos : (0 : ℝ) < N := by linarith
  have hN₀ : N₀ ≤ N := (le_max_right _ _).trans hN
  have hB := (div_le_iff₀ (Real.rpow_pos_of_pos hNpos (2 : ℝ))).mp (hsmall N hN₀)
  rw [Real.rpow_ofNat] at hB
  have hVsmall : V ≤ (1 / 2 : ℝ) * (N : ℝ) ^ 2 := by linarith [hVlog]
  have ht' : t ≤ 2 := by linarith
  have hVt : V * t ≤ (N : ℝ) ^ 2 := by
    calc
      _ ≤ V * 2 := mul_le_mul_of_nonneg_left ht' hV
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_right hVsmall (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 4 * (N : ℝ) ^ 2 := by linarith [hVt]
    _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = _ := by ring

end ChaosF.Proofs
