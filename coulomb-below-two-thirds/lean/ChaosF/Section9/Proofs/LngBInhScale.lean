module

public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 9: scales for the inherited-set work bound (L10058–10272, L11152–11178) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eW)
open S9 (xT lp_absorb)

private lemma lngB_inh_pair_power {N : ℕ} (hn : (0 : ℝ) < N) (D : Block N) :
    charge N / D.ε / sc eW N ^ 2 = (N : ℝ) ^ (-1 + D.β - 2 * eW) := by
  have hs : sc eW N ^ 2 = (N : ℝ) ^ (eW * 2) :=
    (Real.rpow_mul_natCast hn.le _ 2).symm
  rw [hs]
  unfold charge Block.ε coreRadius
  rw [← Real.rpow_neg_one, ← Real.rpow_sub hn, ← Real.rpow_sub hn]
  congr 1
  ring

theorem lngB_inh_scale (CR : ℝ) (hCR : 1 ≤ CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : Block N, BetaRange D.β →
      likelihoodScale N ≤ D.k → D.k ≤ CR * likelihoodScale N →
      D.k * (charge N / D.ε / sc eW N ^ 2) ≤ (N : ℝ) ^ (-(1 / 10000) : ℝ) ∧
      2 * sc xT N ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (D.ε / sc eW N) ∧
      D.k ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      (N : ℝ) ^ (8 / 1000 : ℝ) * Real.sqrt (charge N / D.ε / sc eW N ^ 2) ≤
        (N : ℝ) ^ (-(1 / 10000) : ℝ) := by
  obtain ⟨N₁, h₁⟩ := lp_absorb CR (33 * eta) (by norm_num [eta])
  obtain ⟨N₂, h₂⟩ := lp_absorb 2 (1834 * eta) (by norm_num [eta])
  obtain ⟨N₃, h₃⟩ := lp_absorb CR (399685 * eta) (by norm_num [eta])
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro N hN' hN D hβ _ hk
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hpair := lngB_inh_pair_power hn D
  have hCR₀ : 0 ≤ CR := zero_le_one.trans hCR
  have hgain : (N : ℝ) ^ (-1 + D.β - 2 * eW) ≤ (N : ℝ) ^ (-(100448 * eta)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eW, eta]; linarith [hβ.2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpair]
    calc
      _ ≤ (CR * likelihoodScale N) * (N : ℝ) ^ (-1 + D.β - 2 * eW) :=
        mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hn.le _)
      _ ≤ (CR * likelihoodScale N) * (N : ℝ) ^ (-(100448 * eta)) :=
        mul_le_mul_of_nonneg_left hgain (by unfold likelihoodScale; positivity)
      _ = CR * (N : ℝ) ^ (-(133 * eta)) := by
        unfold likelihoodScale
        rw [mul_assoc, ← Real.rpow_add hn]
        congr 2
        ring
      _ ≤ (N : ℝ) ^ (33 * eta) * (N : ℝ) ^ (-(133 * eta)) :=
        mul_le_mul_of_nonneg_right (h₁ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ = _ := by rw [← Real.rpow_add hn]; congr 1; norm_num [eta]
  · calc
      _ ≤ (N : ℝ) ^ (1834 * eta) * sc xT N :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ ≤ _ := by
        unfold Block.ε coreRadius sc
        rw [← Real.rpow_sub hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, eW, eta]; linarith [hβ.2])
  · refine hk.trans ?_
    calc
      _ ≤ (N : ℝ) ^ (399685 * eta) * likelihoodScale N :=
        mul_le_mul_of_nonneg_right (h₃ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ = _ := by unfold likelihoodScale; rw [← Real.rpow_add hn]; congr 1; norm_num [eta]
  · rw [hpair]
    calc
      _ ≤ (N : ℝ) ^ (8 / 1000 : ℝ) * Real.sqrt ((N : ℝ) ^ (-(100448 * eta))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgain) (Real.rpow_nonneg hn.le _)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

#print axioms lngB_inh_scale

end ChaosF.Proofs
