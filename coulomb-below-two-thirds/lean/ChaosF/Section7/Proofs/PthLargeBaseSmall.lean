module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthScales

@[expose] public section

namespace ChaosF.Proofs
/-! The step size and the displacement scale give a power gain over the suffix tolerance. -/

open ChaosF.S7

private theorem pth_large_base_extreme_scales {N : ℕ} (hN : 2 ≤ N) (I : Step N)
    (hs : I.Scales) : 0 < I.h ∧ I.h ≤ sch1 N ∧ scd1 N ≤ I.d := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rcases hs with ⟨hh, hd⟩ | ⟨hh, hd⟩ | ⟨hh, hd⟩
  · rw [hh, hd]
    refine ⟨Real.rpow_pos_of_pos hp _, ?_, ?_⟩
    · apply Real.rpow_le_rpow_of_exponent_le hN1
      norm_num [eta]
    · apply Real.rpow_le_rpow_of_exponent_le hN1
      norm_num [eta]
  · rw [hh, hd]
    exact ⟨Real.rpow_pos_of_pos hp _, le_rfl, le_rfl⟩
  · rw [hh, hd]
    refine ⟨Real.rpow_pos_of_pos hp _, ?_, le_rfl⟩
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [eta]

private theorem pth_large_base_power {N : ℕ} (hN : 2 ≤ N) (I : Step N)
    (hs : I.Scales) :
    I.h * (I.h + a0 I.d N) ≤ 3 * (N : ℝ) ^ (-(37320 * eta)) * (scRf N / scTau N) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hh, hh', hd⟩ := pth_large_base_extreme_scales hN I hs
  have hd₀ : 0 < scd1 N := Real.rpow_pos_of_pos hp _
  let A := (N : ℝ) ^ (-219462 * eta)
  have hA : 0 < A := Real.rpow_pos_of_pos hp _
  have h₁ : I.h ≤ A := hh'.trans (by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [eta])
  have h₂ : scD N * likelihoodScale N ^ (1 / 3 : ℝ) ≤ A := by
    rw [scD, likelihoodScale, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [eta]
  have h₃ : charge N / I.d ^ 2 ≤ A := by
    calc
      _ ≤ charge N / scd1 N ^ 2 := by
        apply div_le_div_of_nonneg_left
        · rw [charge]
          positivity
        · positivity
        · exact pow_le_pow_left₀ hd₀.le hd _
      _ = A := by
        rw [charge, ← Real.rpow_neg_one, scd1, powScale,
          ← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp]
        unfold A
        congr 1
        norm_num [eta]
  calc
    _ ≤ sch1 N * (3 * A) := by
      apply mul_le_mul hh' _ _ (show 0 ≤ sch1 N from Real.rpow_nonneg hp.le _)
      · unfold a0
        linarith
      · apply add_nonneg hh.le
        unfold a0
        have hc : 0 ≤ charge N := by rw [charge]; positivity
        exact add_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
          (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)) (div_nonneg hc (sq_nonneg _))
    _ = _ := by
      unfold sch1 scRf scTau powScale A
      rw [mul_comm ((N : ℝ) ^ _) (3 * _), mul_assoc, ← Real.rpow_add hp]
      rw [← Real.rpow_sub hp, mul_assoc, ← Real.rpow_add hp]
      congr 1
      congr 1
      norm_num [eta]

theorem pth_large_base_small (C : ℝ) (m : ℕ) (G e : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (I : Step N), I.Scales →
      G * ((C * logScale N ^ m) * (I.h * (I.h + a0 I.d N))) ≤ e * (scRf N / scTau N) := by
  obtain ⟨N₀, hsmall⟩ := pth_log_small (3 * G * C / e) (37320 * eta) m (by norm_num [eta])
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN I hs
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ logScale N := Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)
  have hratio : 0 ≤ scRf N / scTau N :=
    div_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  let q := (N : ℝ) ^ (-(37320 * eta))
  have hcoef : 3 * G * C * logScale N ^ m * q ≤ e := by
    have h := hsmall N hN₀
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le] at h
    change (3 * G * C / e) * logScale N ^ m * q ≤ 1 / 2 at h
    calc
      _ = e * ((3 * G * C / e) * logScale N ^ m * q) := by field_simp
      _ ≤ e * (1 / 2) := mul_le_mul_of_nonneg_left h he.le
      _ ≤ e := by linarith
  calc
    _ ≤ G * ((C * logScale N ^ m) * (3 * q * (scRf N / scTau N))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pth_large_base_power hN I hs) (by positivity)) hG
    _ = (3 * G * C * logScale N ^ m * q) * (scRf N / scTau N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hratio

end ChaosF.Proofs
