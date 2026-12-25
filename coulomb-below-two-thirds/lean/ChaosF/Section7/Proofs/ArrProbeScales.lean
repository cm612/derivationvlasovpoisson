module

public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section6.Proofs.ProbeNearIdentity

@[expose] public section

namespace ChaosF.Proofs

open S6

theorem arr_probe_scales (Cf κ : ℝ) (hκ : 0 < κ) (Bs : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → Real.exp (max 1 Cf * scTau N) ≤ 2 ∧
      4 * scTau N + 2 * ((8748 * max 0 (Bs 1) + 364) / gz 1 N + 6 * Cf * scTau N ^ 2) ≤ 1/4 ∧
      κ * scRho N ≤ scRf N ∧ 2 * Cf * scTau N ≤ scBf N / 8 ∧
      2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2 ∧
      16 * scRf N ≤ scBf N := by
  obtain ⟨N₁,h₁⟩ := probe_scales Cf κ hκ Bs
  obtain ⟨N₂,h₂⟩ := pth_work_scales (max 1 Cf)
  refine ⟨N₁ + N₂,?_⟩
  intro N hn hN
  obtain ⟨he,hs,hk,_⟩ := h₁ N (by omega) hN
  have her := (h₂ N (by omega) hN).1
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn1) _
  have ht : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hb : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr' : scRf N ≤ scRf N / scTau N := (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hr ht)
  have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Cf) hτ.le
  have hc' := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) Cf) hτ.le
  refine ⟨he,hs,hk,?_,?_,?_⟩ <;> linarith

end ChaosF.Proofs
