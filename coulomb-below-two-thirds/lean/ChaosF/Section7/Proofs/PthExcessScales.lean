module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Geometry and counting scales for the marker excess -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

private theorem pth_excess_time_scales {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hl : L.Outer ∨ L.InnerL) :
    L.I.h ≤ L.h' ∧ L.h' ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) ∧
    (L.h' / L.I.h) ^ 3 * (L.h' / scTau N) ≤ 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  rcases hl with ho | hi
  · rw [ho.1, ho.2.2.2]
    unfold hMark sch1 scTau powScale
    simp only [← Real.rpow_add hp, ← Real.rpow_sub hp, ← Real.rpow_mul_natCast hp.le]
    exact ⟨Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
      Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])⟩
  · rw [hi.1, hi.2.2.2]
    unfold scH scTau powScale
    simp only [← Real.rpow_sub hp, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
      Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])⟩

theorem pth_excess_scales (Cf : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : Restart N, L.Outer ∨ L.InnerL →
      L.I.h ≤ L.h' ∧ L.h' ≤ 1 / 20 ∧ Cf * (4 * L.h') ≤ 1 / 16 ∧
      5 + 2 * (logScale N ^ 2 + Cf) ≤ (N : ℝ) ∧ 5 * scRf N ≤ scTau N ∧
      N * scTau N * (5 * scRf N) ^ 2 * ff N ≤ 1 ∧
      (L.h' / L.I.h) ^ 3 * (L.h' / scTau N) ≤ 1 := by
  let K := max 1 Cf
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨Nt, ht⟩ := cap_small_power (1 / 5) (min (1 / 20) (1 / (64 * K)))
    (by norm_num) (lt_min (by norm_num) (by positivity))
  obtain ⟨Nc, hc⟩ := cap_small_power (1 / 10) (25 : ℝ)⁻¹ (by norm_num) (by norm_num)
  obtain ⟨Nl, hlog⟩ := pth_log_small (7 + 2 * |Cf|) 1 2 (by norm_num)
  refine ⟨Nt + Nc + Nl, ?_⟩
  intro N hN₀ hN L hl
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hp.le _
  have hR : 0 ≤ scRf N := Real.rpow_nonneg hp.le _
  have hh' : 0 ≤ L.h' := by
    rcases hl with ho | hi
    · rw [ho.2.2.2]
      exact mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
    · rw [hi.2.2.2]
      exact Real.rpow_nonneg hp.le _
  obtain ⟨hle, hsmall, hratio⟩ := pth_excess_time_scales hN L hl
  have ht' := hsmall.trans (ht N (by omega))
  have hCf : Cf * (4 * L.h') ≤ 1 / 16 := by
    have hbound := (le_div_iff₀ (by positivity : 0 < 64 * K)).mp (ht'.trans (min_le_right _ _))
    linarith only [hbound, mul_le_mul_of_nonneg_right (le_max_right 1 Cf) (show 0 ≤ 4 * L.h' by positivity)]
  have hsize : 5 + 2 * (logScale N ^ 2 + Cf) ≤ (N : ℝ) := by
    have hl₂ : 1 ≤ logScale N ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (st_logScale_one hN) 2
    have hb := hlog N (by omega)
    rw [Real.rpow_one] at hb
    have h' := (div_le_iff₀ hp).mp hb
    nlinarith only [h', hp, le_abs_self Cf, mul_le_mul_of_nonneg_left hl₂
      (show 0 ≤ 5 + 2 * |Cf| by positivity)]
  have h25 : (25 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    have h := hc N (by omega)
    rw [Real.rpow_neg hp.le] at h
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hp _)) h
  have hrad : 5 * scRf N ≤ scTau N := calc
    _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) * scRf N :=
      mul_le_mul_of_nonneg_right ((by norm_num : (5 : ℝ) ≤ 25).trans h25) hR
    _ ≤ _ := by
      unfold scRf scTau powScale
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hff : ff N = (N : ℝ) ^ (1 - (100194 + 2 * 501919) * eta) := by
    unfold ff scTau scRf powScale
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hcount : (N : ℝ) * scTau N * (5 * scRf N) ^ 2 * ff N ≤ 1 := calc
    _ = 25 * ff N ^ 2 := by unfold ff; ring
    _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) * ff N ^ 2 := mul_le_mul_of_nonneg_right h25 (sq_nonneg _)
    _ ≤ _ := by
      rw [hff, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  exact ⟨hle, ht'.trans (min_le_left _ _), hCf, hsize, hrad, hcount, hratio⟩

end ChaosF.Proofs
