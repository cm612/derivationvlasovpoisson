module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.SparseCells

/-! # Scale bounds for the launch position and phase balls -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

lemma lngA_ball_mean {N : ℕ} (hN : 2 ≤ N) :
    1 + (1 : ℝ) * (N * (2 * (10 * logScale N * scD N)) ^ 3) ≤ 10 ^ 11 * logScale N ^ 3 ∧
    1 + sc xrho N * (N * (2 * (100 * sc (xT + xf) N)) ^ 3) ≤ 10 ^ 11 * logScale N ^ 3 ∧
    1 + N * (2 * (100 * sc (xT + xD) N)) ^ 3 * (20 * sc xo N) ^ 3 ≤
      10 ^ 11 * logScale N ^ 3 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn
  have hlog : 1 ≤ logScale N ^ 3 := one_le_pow₀ (st_logScale_one hN)
  have hpow : scD N ^ 3 = (N : ℝ)⁻¹ := by
    unfold scD
    rw [← Real.rpow_mul_natCast hn₀.le, show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hsc3 (x : ℝ) : sc x N ^ 3 = sc (x * 3) N := by
    unfold sc
    rw [← Real.rpow_mul_natCast hn₀.le, Nat.cast_ofNat]
  have hmul (x y : ℝ) : sc x N * sc y N = sc (x + y) N :=
    (Real.rpow_add hn₀ x y).symm
  have hsc1 : (N : ℝ) = sc 1 N := (Real.rpow_one _).symm
  have hsc_le (x : ℝ) (hx : x ≤ 0) : sc x N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn hx
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = 1 + 8000 * logScale N ^ 3 := by
        calc
          _ = 1 + 8000 * logScale N ^ 3 * ((N : ℝ) * scD N ^ 3) := by ring
          _ = _ := by rw [hpow, mul_inv_cancel₀ hn₀.ne', mul_one]
      _ ≤ _ := by linarith
  · have hscale : sc xrho N * (N * sc (xT + xf) N ^ 3) ≤ 1 := by
      rw [hsc3, hsc1, hmul 1 ((xT + xf) * 3), hmul]
      exact hsc_le _ (by norm_num [xrho, xT, xD, xf, xs, eta])
    calc
      _ = 1 + 8000000 * (sc xrho N * (N * sc (xT + xf) N ^ 3)) := by ring
      _ ≤ _ := by linarith
  · have hscale : (N : ℝ) * sc (xT + xD) N ^ 3 * sc xo N ^ 3 ≤ 1 := by
      rw [hsc3, hsc3, hsc1, hmul 1 ((xT + xD) * 3), hmul]
      exact hsc_le _ (by norm_num [xT, xD, xo, eta])
    calc
      _ = 1 + 64000000000 * ((N : ℝ) * sc (xT + xD) N ^ 3 * sc xo N ^ 3) := by ring
      _ ≤ _ := by linarith

lemma lngA_lc_absorb {N : ℕ} (hN : 2 ≤ N) (P P' : Pm) (hp : 0 < P.C)
    (hc : 10 ^ 11 * P.C ≤ P'.C) (hm : P.mc + 3 ≤ P'.mc) :
    P.Lc N * (10 ^ 11 * logScale N ^ 3) ≤ P'.Lc N := by
  have hlog := st_logScale_one hN
  have hC : 0 ≤ 10 ^ 11 * P.C := by positivity
  have hpow : logScale N ^ (P.mc + 3) ≤ logScale N ^ P'.mc :=
    pow_le_pow_right₀ hlog hm
  calc
    _ = (10 ^ 11 * P.C) * logScale N ^ (P.mc + 3) := by unfold Pm.Lc; rw [pow_add]; ring
    _ ≤ (10 ^ 11 * P.C) * logScale N ^ P'.mc := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hlog) _)

end ChaosF.Proofs
