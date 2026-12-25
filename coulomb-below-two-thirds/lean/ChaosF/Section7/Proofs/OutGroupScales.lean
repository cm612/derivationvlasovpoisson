module

public import ChaosF.Section7.Proofs.OutGroupBlock
public import ChaosF.Section4.Proofs.MissPath

/-! # Uniform power comparisons for the long-step group covers -/

@[expose] public section

namespace ChaosF.Proofs

open S7 S3

/-- Both long-step lengths satisfy the affine-cover smallness condition and
the scale comparisons needed for the force and tube budgets. -/
theorem out_group_scales {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ β : ℝ, BetaRange β →
      ∀ h : ℝ, h = sch1 N ∨ h = scHm N →
      let d := scd1 N
      let A := charge N / coreRadius β N
      charge N * h ^ 2 ≤ c * d ^ 3 ∧ d ≤ h ∧ (N : ℝ) ^ (-10 : ℝ) ≤ h ∧
        h * scBigH N ≤ d ∧ h ^ 2 ≤ d ∧ h * A / sc eUm N ≤ d ∧
        h ^ 2 * A / sc ehs N ≤ d ∧ (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 * d := by
  obtain ⟨N₀, hN₀⟩ := cap_small_power (0.268359 : ℝ) c (by norm_num) hc
  refine ⟨N₀, ?_⟩
  intro N hN hN2 β hβ h hh
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := by linarith
  obtain ⟨e, he, helo, hehi⟩ : ∃ e : ℝ, h = (N : ℝ) ^ e ∧ -0.233783 ≤ e ∧ e ≤ -0.219583 := by
    rcases hh with hh | hh
    · exact ⟨-0.219583, by rw [hh]; unfold sch1 powScale; congr 1; norm_num [eta], by norm_num, le_rfl⟩
    · exact ⟨-0.233783, by rw [hh]; unfold scHm powScale; congr 1; norm_num [eta], le_rfl, by norm_num⟩
  have hd : scd1 N = (N : ℝ) ^ (-0.390269 : ℝ) := by norm_num [scd1, powScale, eta]
  have hi : scBigH N = (N : ℝ) ^ (-0.173979 : ℝ) := by norm_num [scBigH, powScale, eta]
  have hq : charge N = (N : ℝ) ^ (-1 : ℝ) := by simp [charge, Real.rpow_neg_one]
  have hA : charge N / coreRadius β N = (N : ℝ) ^ (β - 1) := by
    rw [hq, coreRadius, ← Real.rpow_sub hn]
    congr 1
    ring
  have hU : sc eUm N = (N : ℝ) ^ (-(0.043635 + 1.0752 * 0.020069) : ℝ) := by
    norm_num [sc, eUm, eU, lStar, eP, eta]
  have hs : sc ehs N = (N : ℝ) ^ (-0.252 : ℝ) := by norm_num [sc, ehs, eta]
  have hβhi := hβ.2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq, he, hd, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
      ← Real.rpow_add hn]
    calc
      _ ≤ (N : ℝ) ^ ((-0.268359 : ℝ) + (-0.390269) * 3) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num at *; linarith)
      _ ≤ _ := by
        rw [Real.rpow_add hn]
        exact mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
  · rw [hd, he]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · rw [he, hi, hd, ← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · rw [he, hd, ← Real.rpow_mul_natCast hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  · rw [he, hA, hU, hd, ← Real.rpow_add hn, ← Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num at *; linarith)
  · rw [he, hA, hs, hd, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn, ← Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num at *; linarith)
  · rw [hd, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

end ChaosF.Proofs
