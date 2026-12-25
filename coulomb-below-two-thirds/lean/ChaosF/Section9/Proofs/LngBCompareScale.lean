module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Absorbing the bounded-group contribution in the long comparison -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set

theorem lngB_compare_scale (P : Pm) (hC : 0 < P.C) (C : ℝ) (hc : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ β : ℝ, BetaRange β →
      ∀ t ∈ Icc 0 (2 * sc xT N), ∀ m : ℕ, m ≤ P.m₀ →
      C * logScale N * (charge N / coreRadius β N + Real.sqrt (charge N / coreRadius β N) *
          ((m : ℝ) * (sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)))) +
          (charge N / coreRadius β N) * t) ≤
        (N : ℝ) ^ (-(1 / 100 : ℝ)) * scBigH N := by
  let A := C * (3 + (P.m₀ : ℝ) * (1 + 3 * P.C))
  obtain ⟨N₀, hlog⟩ := pth_log_small A (7 / 100) (P.mc + 1) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN β hβ t ht m hm
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  let p := charge N / coreRadius β N
  let q := (N : ℝ) ^ (-(261 / 1000 : ℝ))
  let H := sc xT N
  have hpq : p ≤ q := by
    unfold p q charge coreRadius
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hβ.2])
  have hq₀ : 0 ≤ q := Real.rpow_nonneg hp.le _
  have hH₀ : 0 ≤ H := Real.rpow_nonneg hp.le _
  have hH₁ : H ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [xT, eta])
  have hsqrt : Real.sqrt p * H ≤ q := by
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpq) hH₀).trans ?_
    unfold H q sc
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xT, eta])
  have hd : sc xD N ≤ H :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xD, xT, eta])
  have hsmall : (N : ℝ) ^ (-10 : ℝ) ≤ H :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xT, eta])
  have htH : t + (N : ℝ) ^ (-10 : ℝ) ≤ 3 * H := by linarith [ht.2]
  have ht₂ : t ≤ 2 := ht.2.trans (by linarith)
  have hmR : (m : ℝ) ≤ P.m₀ := by exact_mod_cast hm
  have hL₁ := st_logScale_one hN
  have hL₀ : 0 ≤ logScale N := zero_le_one.trans hL₁
  have hLc : 0 ≤ P.Lc N := by unfold Pm.Lc; positivity
  have hterm : sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)) ≤ H * (1 + 3 * P.Lc N) := by
    refine (add_le_add hd (mul_le_mul_of_nonneg_left htH hLc)).trans_eq ?_
    ring
  have hmiddle : Real.sqrt p * ((m : ℝ) *
      (sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)))) ≤ q * ((P.m₀ : ℝ) * (1 + 3 * P.Lc N)) := by
    calc
      _ ≤ Real.sqrt p * ((m : ℝ) * (H * (1 + 3 * P.Lc N))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)) (by positivity)
      _ = (Real.sqrt p * H) * ((m : ℝ) * (1 + 3 * P.Lc N)) := by ring
      _ ≤ _ := mul_le_mul hsqrt (mul_le_mul_of_nonneg_right hmR (by positivity)) (by positivity) hq₀
  have htotal := add_le_add (add_le_add hpq hmiddle)
    (mul_le_mul hpq ht₂ ht.1 hq₀)
  have hlogpow : 1 ≤ logScale N ^ P.mc := one_le_pow₀ hL₁
  have hcoef : 3 + (P.m₀ : ℝ) * (1 + 3 * P.Lc N) ≤
      (3 + (P.m₀ : ℝ) * (1 + 3 * P.C)) * logScale N ^ P.mc := by
    unfold Pm.Lc
    nlinarith [mul_le_mul_of_nonneg_left hlogpow (show 0 ≤ (P.m₀ : ℝ) by positivity)]
  have hA : A * logScale N ^ (P.mc + 1) ≤ (N : ℝ) ^ (7 / 100 : ℝ) := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hp (7 / 100 : ℝ))).mp (hlog N hN₀)
    linarith [show 0 ≤ (N : ℝ) ^ (7 / 100 : ℝ) from Real.rpow_nonneg hp.le _]
  calc
    _ ≤ C * logScale N * (q + q * ((P.m₀ : ℝ) * (1 + 3 * P.Lc N)) + q * 2) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = C * logScale N * (3 + (P.m₀ : ℝ) * (1 + 3 * P.Lc N)) * q := by ring
    _ ≤ (A * logScale N ^ (P.mc + 1)) * q := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef
        (show 0 ≤ C * logScale N by positivity)) hq₀
      refine hh.trans_eq ?_
      unfold A
      rw [pow_succ]
      ring
    _ ≤ (N : ℝ) ^ (7 / 100 : ℝ) * q := mul_le_mul_of_nonneg_right hA hq₀
    _ ≤ _ := by
      unfold q scBigH powScale
      simp only [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

end ChaosF.Proofs
