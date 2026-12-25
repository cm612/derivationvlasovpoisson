module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section9.Proofs.OmiMixedScales

/-! # Part F, Section 9: power gains in the old-block exterior estimate (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3
open S9 (xr)

private lemma lngB_ext_internal_gain {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : BetaRange β) :
    (charge N / coreRadius β N) / sc xr N ≤ sc (-(623 * eta)) N * scBigH N := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hH : scBigH N = sc eH N := by norm_num [scBigH, powScale, sc, eH]
  rw [hH]
  unfold charge coreRadius sc
  rw [← Real.rpow_neg_one, ← Real.rpow_sub hn, ← Real.rpow_sub hn, ← Real.rpow_add hn]
  apply Real.rpow_le_rpow_of_exponent_le hn1
  norm_num [xr, eH, eta]
  linarith [hβ.2]

theorem lngB_ext_cost (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ β, BetaRange β →
      r.C * logScale N ^ r.m * (charge N / coreRadius β N) *
        (1 / sc eUm N + scBigH N / sc ehs N) +
      r.m₀ * (32 * Real.pi * (charge N / coreRadius β N) / sc xr N) ≤ scBigH N := by
  obtain ⟨N₁, h₁⟩ := pth_log_small (2 * r.C) (9 / 1000) r.m (by norm_num)
  obtain ⟨N₂, h₂⟩ := pth_log_small (r.m₀ * (32 * Real.pi)) (623 * eta) 0 (by norm_num [eta])
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN' hN β hβ
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbig : 0 ≤ scBigH N := Real.rpow_nonneg hn.le _
  have hlog : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hC := hr.2.2.1
  have hcross : r.C * logScale N ^ r.m * (charge N / coreRadius β N) *
      (1 / sc eUm N + scBigH N / sc ehs N) ≤ (1 / 2) * scBigH N := by
    calc
      _ ≤ (r.C * logScale N ^ r.m) * (2 * sc (-(9 / 1000)) N * scBigH N) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (omi_cross_gain hN hβ) (by positivity)
      _ = ((2 * r.C) * logScale N ^ r.m / (N : ℝ) ^ (9 / 1000 : ℝ)) * scBigH N := by
        unfold sc
        rw [Real.rpow_neg hn.le, div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h₁ N ((le_max_left _ _).trans hN')) hbig
  have hinternal : r.m₀ * (32 * Real.pi * (charge N / coreRadius β N) / sc xr N) ≤
      (1 / 2) * scBigH N := by
    calc
      _ = (r.m₀ * (32 * Real.pi)) * ((charge N / coreRadius β N) / sc xr N) := by ring
      _ ≤ (r.m₀ * (32 * Real.pi)) * (sc (-(623 * eta)) N * scBigH N) :=
        mul_le_mul_of_nonneg_left (lngB_ext_internal_gain hN hβ) (by positivity)
      _ = (r.m₀ * (32 * Real.pi) / (N : ℝ) ^ (623 * eta)) * scBigH N := by
        unfold sc
        rw [Real.rpow_neg hn.le, div_eq_mul_inv, mul_assoc]
        ring
      _ ≤ _ := by
        have h := h₂ N ((le_max_right _ _).trans hN')
        simp only [pow_zero, mul_one] at h
        exact mul_le_mul_of_nonneg_right h hbig
  exact (add_le_add hcross hinternal).trans_eq (by ring)

#print axioms lngB_ext_cost

end ChaosF.Proofs
