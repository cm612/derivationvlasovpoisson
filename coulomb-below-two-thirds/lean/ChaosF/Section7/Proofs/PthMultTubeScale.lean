module

public import ChaosF.Section7.Proofs.PthMultScale
public import ChaosF.Section6.Proofs.PairCapScales

/-! # Radius and velocity scales for multiplier tubes -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

private theorem pth_mult_tube_GG {N : ℕ} (hp : (0 : ℝ) < N) :
    GG N = (N : ℝ) ^ (-1 + (2 / 50 - 100194 + 2 * 501919) * eta) := by
  unfold GG gz gg charge scTau scRf powScale
  rw [← Real.rpow_neg_one]
  simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp]
  congr 1
  push_cast
  ring

theorem pth_mult_tube_scales (Cf : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      6 * scRf N ≤ powScale (-340000) N ∧
      powScale (-340000) N ≤ scTau N ∧
      powScale (-340000) N / scTau N ≤ powScale (-80000) N ∧
      256 * scTau N * scRf N * GG N ≤ (powScale (-340000) N) ^ 2 ∧
      128 * GG N + 2 * |Cf| * scTau N ≤ powScale (-80000) N ∧
      Cf * scTau N ^ 2 ≤ 1 / 16 := by
  let K := max 256 (16 * |Cf|)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N₀, hsmall⟩ := cap_small_power (1 / 100) K⁻¹ (by norm_num) (inv_pos.mpr hK)
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hK' : K ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h := hsmall N hN₀
    rw [Real.rpow_neg hp.le] at h
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hp _)) h
  have gain {C a b : ℝ} (hC : C ≤ K) (hab : 1 / 100 + a ≤ b) :
      C * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
    calc
      _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right (hC.trans hK') (Real.rpow_nonneg hp.le _)
      _ = _ := (Real.rpow_add hp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn hab
  have h256 : (256 : ℝ) ≤ K := le_max_left _ _
  have hAbs : 16 * |Cf| ≤ K := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold scRf powScale
    exact gain ((by norm_num : (6 : ℝ) ≤ 256).trans h256) (by norm_num [eta])
  · unfold scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  · unfold scTau powScale
    rw [← Real.rpow_sub hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  · rw [pth_mult_tube_GG hp]
    unfold scTau scRf powScale
    rw [mul_assoc 256, mul_assoc 256, ← Real.rpow_add hp, ← Real.rpow_add hp,
      ← Real.rpow_mul_natCast hp.le]
    exact gain h256 (by norm_num [eta])
  · have h₁ : 256 * GG N ≤ powScale (-80000) N := by
      rw [pth_mult_tube_GG hp]
      exact gain h256 (by norm_num [eta, powScale])
    have h₂ : 4 * |Cf| * scTau N ≤ powScale (-80000) N := by
      unfold scTau powScale
      exact gain ((by linarith [abs_nonneg Cf] : 4 * |Cf| ≤ 16 * |Cf|).trans hAbs) (by norm_num [eta])
    linarith
  · have h₁ : 16 * |Cf| * scTau N ^ 2 ≤ 1 := by
      unfold scTau powScale
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_zero (N : ℝ)]
      exact gain hAbs (by norm_num [eta])
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self Cf) (sq_nonneg (scTau N))
    linarith

end ChaosF.Proofs
