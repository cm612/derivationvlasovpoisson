module

public import ChaosF.Section7.Proofs.PthScales

/-! # Uniform power saving for the change of coefficient on either step length -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_coef_gain (C₁ Cl : ℝ) (m₂ ml : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ h : ℝ, scH N ≤ h →
      (C₁ * logScale N ^ m₂ * scTau N) *
        (4 * (C₁ * logScale N ^ m₂) * (4 * (Cl * logScale N ^ ml) * h)) ≤
      ((N : ℝ) ^ (-(1/100 : ℝ)) * (likelihoodScale N * h)) ^ 2 := by
  obtain ⟨N₀,hb⟩ := pth_log_small (16 * C₁^2 * Cl) (1/100) (2*m₂+ml) (by norm_num)
  refine ⟨N₀,fun N hN hN₂ h hh => ?_⟩
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have ht : 0 < scTau N := Real.rpow_pos_of_pos hp _
  have hh₀ : 0 < scH N := Real.rpow_pos_of_pos hp _
  have hh' : 0 < h := hh₀.trans_le hh
  have hlog := (div_le_iff₀ (by positivity : 0 < (N:ℝ) ^ (1/100 : ℝ))).mp (hb N hN)
  have hscale : (N:ℝ) ^ (1/100 : ℝ) * scTau N ≤
      ((N:ℝ) ^ (-(1/100 : ℝ)) * likelihoodScale N) ^ 2 * scH N := by
    unfold likelihoodScale scH scTau powScale
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  calc
    _ = (16 * C₁^2 * Cl * logScale N ^ (2*m₂+ml)) * scTau N * h := by
      rw [pow_add, Nat.mul_comm 2, pow_mul]
      ring
    _ ≤ (N:ℝ) ^ (1/100 : ℝ) * scTau N * h := by
      apply mul_le_mul_of_nonneg_right _ hh'.le
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact hlog.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    _ ≤ ((N:ℝ) ^ (-(1/100 : ℝ)) * likelihoodScale N) ^ 2 * h * h :=
      mul_le_mul_of_nonneg_right
        (hscale.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))) hh'.le
    _ = _ := by ring

end ChaosF.Proofs
