module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales

/-! # The inherited mark mean is bounded by the crowd threshold -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9

theorem lngA_inh_crowd (P : Pm) (hC : 0 < P.C) (hr : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : Block N, BetaRange D.β →
      likelihoodScale N ≤ D.k → D.k ≤ P.CR * likelihoodScale N → ∀ V : ℝ,
      sc xr N ≤ V → V ≤ 2 * (par D).Rmax N →
      P.Lc N * S3.markMean (par D) N V ≤ (par D).crowd N V := by
  obtain ⟨c, hc, _, N₁, hparams⟩ := long_params_proof P.CR hr
  obtain ⟨N₂, hlog⟩ := pth_log_small P.C c P.mc hc
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN₀ hN D hβ hk₁ hk₂ V hV₁ hV₂
  obtain ⟨_, hratio⟩ := hparams N (by omega) hN D hβ hk₁ hk₂
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hk : 0 < D.k := (Real.rpow_pos_of_pos hNpos _ : 0 < likelihoodScale N).trans_le hk₁
  have hV : 0 < V := (lp_sc_pos hN₂ xr).trans_le hV₁
  have hH : 0 < sc xT N := lp_sc_pos hN₂ xT
  have hR₁ : 0 < (par D).R1 N := lp_R1_pos N hN₂ D.β D.k
  have hHV : 0 < (par D).HV N V := mul_pos hH (lt_min one_pos (div_pos hR₁ hV))
  have hHVle : (par D).HV N V ≤ sc xT N :=
    mul_le_of_le_one_right hH.le (min_le_left _ _)
  have hY : 0 < (par D).crowd N V := lp_crowd_pos N hN₂ D.β D.k hk V hV
  have hnc : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hNpos.le _
  have hX : S3.markMean (par D) N V ≤ (N : ℝ) ^ (-c) * (par D).crowd N V := by
    have h := (div_le_iff₀ (mul_pos hHV hY)).mp (hratio V hV₁ hV₂)
    apply le_of_mul_le_mul_left _ hH
    calc
      _ ≤ (N : ℝ) ^ (-c) * ((par D).HV N V * (par D).crowd N V) := h
      _ ≤ (N : ℝ) ^ (-c) * (sc xT N * (par D).crowd N V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHVle hY.le) hnc
      _ = _ := by ring
  have hX₀ : 0 ≤ S3.markMean (par D) N V := by unfold S3.markMean; positivity
  have hpow : 0 < (N : ℝ) ^ c := Real.rpow_pos_of_pos hNpos _
  have hLc : P.Lc N ≤ (N : ℝ) ^ c := by
    have h := (div_le_iff₀ hpow).mp (hlog N (by omega))
    unfold Pm.Lc
    linarith
  calc
    _ ≤ (N : ℝ) ^ c * S3.markMean (par D) N V := mul_le_mul_of_nonneg_right hLc hX₀
    _ ≤ (N : ℝ) ^ c * ((N : ℝ) ^ (-c) * (par D).crowd N V) :=
      mul_le_mul_of_nonneg_left hX hpow.le
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, one_mul]

end ChaosF.Proofs
