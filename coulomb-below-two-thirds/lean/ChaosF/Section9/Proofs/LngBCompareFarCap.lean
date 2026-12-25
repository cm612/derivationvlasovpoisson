module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales

/-! # Far-pair and old-block scale gains for the long comparison -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set

theorem lngB_compare_far_cap (A : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ d : ℝ, sc xb N ≤ d →
      A * likelihoodScale N * (charge N * (d ^ 2)⁻¹) ≤ (N : ℝ) ^ (-(1 / 100 : ℝ)) := by
  obtain ⟨N₀, hA⟩ := lp_absorb (max 0 A) (1 / 10) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN d hd
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hxb : 0 < sc xb N := Real.rpow_pos_of_pos hp _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hl : 0 ≤ likelihoodScale N := Real.rpow_nonneg hp.le _
  have hd' : (d ^ 2)⁻¹ ≤ (sc xb N ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hxb 2) (pow_le_pow_left₀ hxb.le hd 2)
  calc
    _ ≤ (max 0 A * likelihoodScale N) * (charge N * (d ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hl) (by positivity)
    _ ≤ (max 0 A * likelihoodScale N) * (charge N * (sc xb N ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hq) (by positivity)
    _ ≤ (((N : ℝ) ^ (1 / 10 : ℝ)) * likelihoodScale N) * (charge N * (sc xb N ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA N hN₀) hl) (by positivity)
    _ ≤ _ := by
      unfold likelihoodScale charge sc
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_neg_one]
      simp only [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xb, eta])

theorem lngB_compare_old_scale (C C' : ℝ) (hc : 0 < C) (hc' : 0 < C') :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ t ∈ Icc 0 (scBigH N),
      C * logScale N * (charge N / coreRadius β N + Real.sqrt (charge N / coreRadius β N) *
        (C' * (likelihoodScale N * scBigH N)) + (charge N / coreRadius β N) * t) ≤
        (N : ℝ) ^ (-(1 / 100 : ℝ)) * scBigH N := by
  obtain ⟨N₀, hlog⟩ := pth_log_small (C * (2 + C')) (1 / 50) 1 (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN β hβ t ht
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  let p := charge N / coreRadius β N
  let q := (N : ℝ) ^ (-(261 / 1000 : ℝ))
  let r := (N : ℝ) ^ (-(3 / 100 : ℝ))
  let H := scBigH N
  have hpq : p ≤ q := by
    unfold p q charge coreRadius
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hβ.2])
  have hq : q ≤ r := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hr : 0 ≤ r := Real.rpow_nonneg hp.le _
  have hH : 0 ≤ H := Real.rpow_nonneg hp.le _
  have hhead : p ≤ r * H := by
    refine hpq.trans ?_
    unfold q r H scBigH powScale
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hsqrt : Real.sqrt p * likelihoodScale N ≤ r := by
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpq) (Real.rpow_nonneg hp.le _)).trans ?_
    unfold q r
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hmiddle : Real.sqrt p * (C' * (likelihoodScale N * H)) ≤ C' * (r * H) := by
    calc
      _ = C' * ((Real.sqrt p * likelihoodScale N) * H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hH) hc'.le
  have hlast : p * t ≤ r * H := mul_le_mul (hpq.trans hq) ht.2 ht.1 hr
  have hcoef : (C * (2 + C')) * logScale N ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
    have hpow : 0 < (N : ℝ) ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hp _
    have hl := (div_le_iff₀ hpow).mp (hlog N hN₀)
    rw [pow_one] at hl
    linarith
  have hl : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_nonneg (by linarith)
  calc
    _ ≤ C * logScale N * (r * H + C' * (r * H) + r * H) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hhead hmiddle) hlast) (mul_nonneg hc.le hl)
    _ = ((C * (2 + C')) * logScale N) * (r * H) := by ring
    _ ≤ (N : ℝ) ^ (1 / 50 : ℝ) * (r * H) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hr hH)
    _ = _ := by
      unfold r H
      rw [← mul_assoc, ← Real.rpow_add hp]
      norm_num

end ChaosF.Proofs
