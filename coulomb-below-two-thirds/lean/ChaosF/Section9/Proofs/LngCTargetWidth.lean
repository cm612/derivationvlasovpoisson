module

public import ChaosF.Section9.Proofs.LngCTargetSlab

/-! # Width and velocity factors in the target-list mean -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9

theorem lngC_target_width {N : ℕ} (hN : 2 ≤ N) {z U : ℝ} (hu : 0 < U)
    (hz : z ≤ lngC_M) (hs : min 1 U = sc (z - lngC_M) N)
    (hl : logScale N ^ 4 ≤ sc (1 / 100000 : ℝ) N) :
    lngC_width N z U ^ 2 * min 1 (U ^ 3) ≤ sc (2 * xT + 2 * eW - 8 * lngC_M / 3) N := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hs₀ (x : ℝ) : 0 < sc x N := Real.rpow_pos_of_pos hn _
  have hmin : min 1 (U ^ 3) = (min 1 U) ^ 3 := by
    rcases le_total U 1 with h | h
    · rw [min_eq_right h, min_eq_right (show U ^ 3 ≤ 1 by
        simpa only [one_pow] using pow_le_pow_left₀ hu.le h 3)]
    · rw [min_eq_left h, min_eq_left (one_le_pow₀ h), one_pow]
  unfold lngC_width
  split_ifs with h
  · rw [hmin, hs]
    unfold sc
    simp only [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by push_cast; linarith)
  · have hUm : U / max 1 U = min 1 U := by
      rcases le_total U 1 with h | h
      · rw [max_eq_left h, min_eq_right h, div_one]
      · rw [max_eq_right h, min_eq_left h, div_self hu.ne']
    have hwidth : sc (xT - z) N * U / max 1 U = sc (xT - lngC_M) N := by
      rw [mul_div_assoc, hUm, hs]
      unfold sc
      rw [← Real.rpow_add hn, show xT - z + (z - lngC_M) = xT - lngC_M by ring]
    have hU : U ≤ sc ((1 / 100000 : ℝ) + eW) N := by
      refine (le_of_lt (lt_of_not_ge h)).trans ?_
      exact (mul_le_mul_of_nonneg_right hl (hs₀ _).le).trans_eq (Real.rpow_add hn _ _).symm
    rw [hwidth]
    calc
      _ ≤ sc (xT - lngC_M) N ^ 2 * sc ((1 / 100000 : ℝ) + eW) N ^ 3 :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (pow_le_pow_left₀ hu.le hU 3)) (sq_nonneg _)
      _ ≤ _ := by
        unfold sc
        simp only [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [xT, xD, eW, lngC_M, eta])

theorem lngC_target_width_exponent :
    1 + xT - lngC_M + (2 * xT + 2 * eW - 8 * lngC_M / 3) ≤ -(1 / 20000 : ℝ) := by
  norm_num [xT, xD, eW, lngC_M, eta]

end ChaosF.Proofs
