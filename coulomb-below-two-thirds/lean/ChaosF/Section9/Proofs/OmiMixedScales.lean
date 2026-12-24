module

public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section4.FrameDefs
public import ChaosF.Section3.Proofs.SparseCells

/-! # The power gain in the mixed impulse (L11224–11234) -/

@[expose] public section

namespace ChaosF.Proofs

open S3

lemma omi_cross_gain {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : BetaRange β) :
    charge N / coreRadius β N * (1 / sc eUm N + scBigH N / sc ehs N) ≤
      2 * sc (-(9 / 1000)) N * scBigH N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₀ : (0 : ℝ) < N := by linarith
  have hH : scBigH N = sc eH N := by norm_num [scBigH, powScale, sc, eH]
  rw [hH, mul_add, mul_assoc, two_mul]
  apply add_le_add
  · unfold charge coreRadius sc
    rw [← Real.rpow_neg_one, ← Real.rpow_sub h₀, one_div, ← Real.rpow_neg h₀.le,
      ← Real.rpow_add h₀, ← Real.rpow_add h₀]
    apply Real.rpow_le_rpow_of_exponent_le h
    norm_num [eUm, eU, lStar, eP, eH, eta]
    linarith [hβ.2]
  · unfold charge coreRadius sc
    rw [← Real.rpow_neg_one, ← Real.rpow_sub h₀, ← Real.rpow_sub h₀,
      ← Real.rpow_add h₀, ← Real.rpow_add h₀]
    apply Real.rpow_le_rpow_of_exponent_le h
    norm_num [ehs, eH, eta]
    linarith [hβ.2]

theorem omi_mixed_budget (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β →
      ∀ k Y : ℝ, 0 ≤ k → k ≤ r.CR * likelihoodScale N →
      Y ≤ (N : ℝ) ^ (-r.c) * k * min (scBigH N) (scds N) →
      (1 + r.C) * Y + k * (r.C * logScale N ^ r.m * (charge N / coreRadius β N) *
        (1 / sc eUm N + scBigH N / sc ehs N)) ≤
        (N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N) := by
  let c := min (r.c / 2) (1 / 250)
  have hc : 0 < c := lt_min (half_pos hr.2.2.2) (by norm_num)
  obtain ⟨Na, ha⟩ := pth_log_small ((1 + r.C) * r.CR) (r.c - c) 0
    (by unfold c; linarith [min_le_left (r.c / 2) (1 / 250 : ℝ), hr.2.2.2])
  obtain ⟨Nb, hb⟩ := pth_log_small (2 * r.CR * r.C) (9 / 1000 - c) r.m
    (by unfold c; linarith [min_le_right (r.c / 2) (1 / 250 : ℝ)])
  refine ⟨c, hc, max Na Nb, ?_⟩
  intro N hlarge hN β hβ k Y hk hk' hY
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn.le _
  have hH : 0 ≤ scBigH N := Real.rpow_nonneg hn.le _
  have hL := (st_logScale_one hN)
  have hC := hr.2.2.1
  have hCR := hr.1
  have hpow : 0 < (N : ℝ) ^ (-c) := Real.rpow_pos_of_pos hn _
  have half (a M : ℝ) (hm : M / (N : ℝ) ^ (a - c) ≤ 1 / 2) :
      M * (N : ℝ) ^ (-a) ≤ (1 / 2) * (N : ℝ) ^ (-c) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm hpow.le)
    rw [div_eq_mul_inv, ← Real.rpow_neg hn.le, mul_assoc, ← Real.rpow_add hn]
    ring_nf
  have h₁ := ha N (by omega)
  rw [pow_zero, mul_one] at h₁
  have h₂ := hb N (by omega)
  have hfirst : (1 + r.C) * Y ≤ 1 / 2 * ((N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N)) := by
    calc
      _ ≤ (1 + r.C) * ((N : ℝ) ^ (-r.c) * (r.CR * likelihoodScale N) * scBigH N) := by
        refine mul_le_mul_of_nonneg_left (hY.trans ?_) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk' (by positivity)) (min_le_left _ _)
          (le_min hH (Real.rpow_nonneg hn.le _)) (by positivity)
      _ = ((1 + r.C) * r.CR * (N : ℝ) ^ (-r.c)) * (likelihoodScale N * scBigH N) := by ring
      _ ≤ _ := by
        rw [← mul_assoc (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right
                      (half r.c _ h₁) (by positivity)
  have hsecond : k * (r.C * logScale N ^ r.m * (charge N / coreRadius β N) *
        (1 / sc eUm N + scBigH N / sc ehs N)) ≤
        1 / 2 * ((N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N)) := by
    rw [mul_assoc (r.C * _)]
    have hgain := omi_cross_gain hN hβ
    have hg : 0 ≤ sc (-(9 / 1000)) N := Real.rpow_nonneg hn.le _
    calc
      _ ≤ k * (r.C * logScale N ^ r.m * (2 * sc (-(9 / 1000)) N * scBigH N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain (by positivity)) hk
      _ ≤ (r.CR * likelihoodScale N) * (r.C * logScale N ^ r.m *
          (2 * sc (-(9 / 1000)) N * scBigH N)) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = (2 * r.CR * r.C * logScale N ^ r.m * (N : ℝ) ^ (-(9 / 1000 : ℝ))) *
          (likelihoodScale N * scBigH N) := by unfold sc; ring
      _ ≤ _ := by
        rw [← mul_assoc (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right
                      (half (9/1000) _ h₂) (by positivity)
  linarith

end ChaosF.Proofs
