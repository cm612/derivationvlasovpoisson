module

public import ChaosF.Section3.Proofs.MkLargeG
public import ChaosF.Section9.Proofs.LongParams

/-! # Comparison of the two crowd thresholds -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW eWr params)
open S9

theorem lngB_mark_crowd {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β k : ℝ,
    likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N → ∀ V : ℝ, sc eW N ≤ V →
      (N : ℝ) ^ (1 / 25 : ℝ) ≤ (lp_prm β N k).crowd N V := by
  obtain ⟨N₀,h⟩ := mkl_crowd hC₁
  refine ⟨N₀,fun N hn hN β k hk hk' V hV => (h N hn hN β k hk hk' V hV).trans ?_⟩
  have h₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : (1:ℝ) ≤ N := by linarith
  have hp : (0:ℝ) < N := by linarith
  have hk₀ : 0 < k := lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hk
  have hwr : sc eWr N ≤ sc xr N :=
    Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eWr,xr,eta])
  have hW : 0 < sc eW N := Real.rpow_pos_of_pos hp _
  have hv := hW.trans_le hV
  have hsup := lp_sup_pos N h₂ β k hk₀
  have hr0 := lp_R0_pos N h₂ β k hk₀
  have hR : (lp_prm β N k).R0 N ≤ (params β N k).R0 N :=
    div_le_div_of_nonneg_left
      (show 0 ≤ (N:ℝ)^(6*eta) * k * (lp_prm β N k).sup N ^ 2 by positivity)
      (show 0 < sc eWr N from Real.rpow_pos_of_pos hp _) hwr
  unfold Sparse.Params.crowd
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos hW hr0) (mul_le_mul_of_nonneg_left hR hW.le))
    (mul_nonneg (Real.rpow_nonneg hp.le _) (div_nonneg hv.le hsup.le))

end ChaosF.Proofs
