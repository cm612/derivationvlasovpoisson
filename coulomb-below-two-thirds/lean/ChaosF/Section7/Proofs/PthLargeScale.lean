module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthScales

@[expose] public section

namespace ChaosF.Proofs
open ChaosF.S7

private theorem pth_large_extreme_scales {N : ℕ} (hN : 2 ≤ N) (I : Step N)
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

private theorem pth_large_base {N : ℕ} (hN : 2 ≤ N) (I : Step N)
    (hs : I.Scales) :
    I.h ^ 2 * (I.h + a0 I.d N) ≤ 3 * (N : ℝ) ^ (-(78316 * eta)) * scRdir N := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hh, hh', hd⟩ := pth_large_extreme_scales hN I hs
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
    _ ≤ (sch1 N) ^ 2 * (3 * A) := by
      apply mul_le_mul (pow_le_pow_left₀ hh.le hh' _) _ _ (by positivity)
      · unfold a0
        linarith
      · apply add_nonneg hh.le
        unfold a0
        have hc : 0 ≤ charge N := by rw [charge]; positivity
        exact add_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
          (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)) (div_nonneg hc (sq_nonneg _))
    _ = _ := by
      unfold sch1 scRdir scRf powScale A
      rw [← Real.rpow_mul_natCast hp.le, mul_comm ((N : ℝ) ^ _) (3 * _),
        mul_assoc, ← Real.rpow_add hp]
      conv_rhs => rw [mul_assoc, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1
      congr 1
      norm_num [eta]

/-- A direct-scale impact supplies enough speed to absorb the step velocity deviation. -/
theorem pth_large_scale (C : ℝ) (m : ℕ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (I : Step N), I.Scales →
    ∀ u : ℝ, scRdir N / I.h ≤ u →
    let Λ := C * logScale N ^ m
    2*Λ*(I.h*(I.h+a0 I.d N) + Λ*(powScale (-9000) N * u)) ≤ u := by
  obtain ⟨N₁, h₁⟩ := pth_log_small (6 * C) (78316 * eta) m (by norm_num [eta])
  obtain ⟨N₂, h₂⟩ := pth_log_small (2 * C ^ 2) (9000 * eta) (m + m) (by norm_num [eta])
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hN₂ I hs u hu Λ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := by linarith
  have hΛ : 0 ≤ Λ := mul_nonneg hC
    (pow_nonneg (Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)) _)
  obtain ⟨hh, _, _⟩ := pth_large_extreme_scales hN₂ I hs
  have hr : 0 < scRdir N := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hp _)
  have hu' : scRdir N ≤ u * I.h := (div_le_iff₀ hh).mp hu
  have hu₀ : 0 ≤ u := (div_pos hr hh).le.trans hu
  let B := (N : ℝ) ^ (-(78316 * eta))
  have hB : 0 ≤ B := (Real.rpow_pos_of_pos hp _).le
  have hb : I.h * (I.h + a0 I.d N) ≤ 3 * B * u := by
    apply (mul_le_mul_iff_right₀ hh).mp
    calc
      _ = I.h ^ 2 * (I.h + a0 I.d N) := by ring
      _ ≤ 3 * B * scRdir N := pth_large_base hN₂ I hs
      _ ≤ (3 * B) * (u * I.h) := mul_le_mul_of_nonneg_left hu' (by positivity)
      _ = _ := by ring
  have hg₁ : 6 * Λ * B ≤ 1 / 2 := by
    have h := h₁ N (by omega)
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le] at h
    dsimp [Λ, B]
    convert h using 1
    ring
  have hg₂ : 2 * Λ ^ 2 * powScale (-9000) N ≤ 1 / 2 := by
    have h := h₂ N (by omega)
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le, pow_add] at h
    unfold Λ powScale
    norm_num at *
    convert h using 1
    ring
  calc
    _ ≤ 2 * Λ * (3 * B * u + Λ * (powScale (-9000) N * u)) :=
      mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity)
    _ = (6 * Λ * B + 2 * Λ ^ 2 * powScale (-9000) N) * u := by ring
    _ ≤ 1 * u := mul_le_mul_of_nonneg_right (by linarith) hu₀
    _ = u := one_mul _

end ChaosF.Proofs
