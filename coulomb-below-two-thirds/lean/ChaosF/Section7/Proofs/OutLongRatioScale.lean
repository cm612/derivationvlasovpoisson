module

public import ChaosF.Section4.StepDefs
public import ChaosF.Section7.Proofs.PthScales

/-! # Absorbing the exterior displacement in the long-step ratio estimate -/

@[expose] public section

namespace ChaosF.Proofs

private lemma out_long_ratio_base {N : ℕ} (hN : 2 ≤ N) (I : Step N)
    (hI : I.Scales) (hd : I.d = scd1 N) :
    I.h ^ 2 * (I.h + a0 I.d N) ≤ 3 * (N : ℝ) ^ (-658628 * eta) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := by linarith
  have hh : 0 < I.h ∧ I.h ≤ sch1 N := by
    rcases hI with ⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩
    · rw [hh]
      exact ⟨Real.rpow_pos_of_pos hn _, Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])⟩
    · rw [hh]
      exact ⟨Real.rpow_pos_of_pos hn _, le_rfl⟩
    · rw [hh]
      exact ⟨Real.rpow_pos_of_pos hn _, Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])⟩
  let A := (N : ℝ) ^ (-219462 * eta)
  have h₁ : I.h ≤ A := hh.2.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]))
  have h₂ : scD N * likelihoodScale N ^ (1 / 3 : ℝ) ≤ A := by
    rw [scD, likelihoodScale, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have h₃ : charge N / I.d ^ 2 = A := by
    rw [hd, charge, ← Real.rpow_neg_one, scd1, powScale,
      ← Real.rpow_mul_natCast hn.le, ← Real.rpow_sub hn]
    unfold A
    congr 1
    norm_num [eta]
  have hbase : 0 ≤ I.h + a0 I.d N := by
    unfold a0
    rw [h₃]
    have hA : 0 ≤ A := Real.rpow_nonneg hn.le _
    have hDp : 0 ≤ scD N * likelihoodScale N ^ (1 / 3 : ℝ) := by
      unfold scD likelihoodScale
      positivity
    exact add_nonneg hh.1.le (add_nonneg hDp hA)
  calc
    _ ≤ (sch1 N) ^ 2 * (3 * A) := by
      refine mul_le_mul (pow_le_pow_left₀ hh.1.le hh.2 _) ?_ hbase (sq_nonneg _)
      unfold a0
      rw [h₃]
      linarith
    _ = _ := by
      unfold sch1 powScale A
      rw [← Real.rpow_mul_natCast hn.le, mul_left_comm, ← Real.rpow_add hn]
      congr 2
      norm_num [eta]

/-- The long-step exterior displacement bound fits beneath the non-small
separation threshold, and twice the small-pair allowance fits as well. -/
theorem out_long_ratio_scale (C : ℝ) (hC : 0 < C) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ I : Step N, I.Scales → I.d = scd1 N →
      2 * (C * logScale N ^ m * (I.h ^ 2 * (I.h + a0 I.d N))) ≤
        powScale (-30) N * scSigma N ∧
      2 * powScale (-40) N ≤ powScale (-30) N := by
  obtain ⟨N₁, h₁⟩ := pth_log_small (3 * C) (31 * eta) m (by norm_num [eta])
  obtain ⟨N₂, h₂⟩ := pth_log_small 1 (10 * eta) 0 (by norm_num [eta])
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hN2 I hI hd
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    exact Real.log_nonneg (by linarith)
  have habsorb : 2 * (3 * C * logScale N ^ m) ≤ (N : ℝ) ^ (31 * eta) := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp (h₁ N ((le_max_left _ _).trans hN))
    linarith
  have htwo : (2 : ℝ) ≤ (N : ℝ) ^ (10 * eta) := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp (h₂ N ((le_max_right _ _).trans hN))
    simp only [pow_zero, mul_one] at h
    linarith
  constructor
  · calc
      _ ≤ 2 * (C * logScale N ^ m * (3 * (N : ℝ) ^ (-658628 * eta))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (out_long_ratio_base hN2 I hI hd) (by positivity)) (by norm_num)
      _ = (2 * (3 * C * logScale N ^ m)) * (N : ℝ) ^ (-658628 * eta) := by ring
      _ ≤ (N : ℝ) ^ (31 * eta) * (N : ℝ) ^ (-658628 * eta) :=
        mul_le_mul_of_nonneg_right habsorb (Real.rpow_nonneg hn.le _)
      _ = _ := by
        simp only [scSigma, powScale]
        rw [← Real.rpow_add hn, ← Real.rpow_add hn]
        congr 1
        norm_num [eta]
  · calc
      _ ≤ (N : ℝ) ^ (10 * eta) * powScale (-40) N :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hn.le _)
      _ = _ := by
        unfold powScale
        rw [← Real.rpow_add hn]
        congr 1
        norm_num [eta]

end ChaosF.Proofs
