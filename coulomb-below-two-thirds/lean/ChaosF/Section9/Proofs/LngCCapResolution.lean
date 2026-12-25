module

public import ChaosF.Section9.Proofs.LngCScales

/-! # Resolution and cutoff margin in the refined long-block capacity bound -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eW)
open S9

theorem lngC_cap_resolution {N : ℕ} (hN : 2 ≤ N) (P : Pm) {δ z U : ℝ}
    (hd : 0 < δ) (hdz : 3 * δ ≤ z) (hz : z ≤ 261 / 1000 + xD)
    (hLv : 4 * sc δ N ≤ P.Lv N) (hfast : logScale N ^ 4 * sc eW N ≤ U) :
    let J := sc (z/3 - δ) N
    let A := lngC_slabLen N z U
    1 ≤ J ∧ J ≤ sc (33/1000) N ∧ sc δ N * (J * J ^ 2) ≤ sc z N ∧
    4 * A * (sc eW N / J) ≤ P.Lv N * lngC_width N z U ∧
    4 * (A / J) * sc eW N ≤ P.Lv N * lngC_width N z U := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn
  dsimp only
  set J := sc (z / 3 - δ) N
  have hJ : 1 ≤ J := Real.one_le_rpow hn (by linarith)
  have hwidth : 4 * lngC_slabLen N z U * (sc eW N / J) ≤ P.Lv N * lngC_width N z U := by
    have hs : sc (xT - z) N * (sc eW N / J) =
        sc δ N * lngC_width N z U := by
      rw [lngC_width, if_pos hfast]
      change (N : ℝ) ^ (xT - z) * ((N : ℝ) ^ eW / (N : ℝ) ^ (z / 3 - δ)) =
        (N : ℝ) ^ δ * (N : ℝ) ^ (xT - 4 * z / 3 + eW)
      rw [← Real.rpow_sub hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
      congr 1
      ring
    have hA : lngC_slabLen N z U ≤ sc (xT - z) N :=
      div_le_self (Real.rpow_nonneg hn₀.le _) (le_max_left _ _)
    have hw : 0 ≤ lngC_width N z U := by
      rw [lngC_width, if_pos hfast]
      exact Real.rpow_nonneg hn₀.le _
    calc
      _ ≤ 4 * sc (xT - z) N * (sc eW N / J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num))
          (div_nonneg (Real.rpow_nonneg hn₀.le _) (zero_le_one.trans hJ))
      _ = (4 * sc δ N) * lngC_width N z U := by rw [mul_assoc, hs, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hLv hw
  refine ⟨hJ, ?_, ?_, hwidth, ?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le hn
    norm_num [xD, eta] at hz
    linarith
  · change (N : ℝ) ^ δ * ((N : ℝ) ^ (z / 3 - δ) * ((N : ℝ) ^ (z / 3 - δ)) ^ 2) ≤
      (N : ℝ) ^ z
    rw [pow_two, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · calc
      _ = 4 * lngC_slabLen N z U * (sc eW N / J) := by ring
      _ ≤ _ := hwidth

theorem lngC_cap_margin :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (D : Block N), BetaRange D.β →
    ∀ z J : ℝ, z ≤ 261/1000 + xD → 1 ≤ J → J ≤ sc (33/1000) N →
    3 * J ^ 2 * (D.ε / sc eW N) ≤ sc (xT - z) N := by
  obtain ⟨N₀, hN₀⟩ := lp_absorb 3 (29/100) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hbig hN D hβ z J hz hJ hJup
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn
  have hJsq : J ^ 2 ≤ (N : ℝ) ^ (66/1000 : ℝ) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hJ) hJup 2).trans ?_
    unfold sc
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have he : D.ε / sc eW N = (N : ℝ) ^ (-D.β - eW) := Real.rpow_sub hn₀ _ _ |>.symm
  have hThree : 3 * J ^ 2 ≤ (N : ℝ) ^ (29/100 + 66/1000 : ℝ) := by
    rw [Real.rpow_add hn₀]
    exact mul_le_mul (hN₀ N hbig) hJsq (sq_nonneg _) (Real.rpow_nonneg hn₀.le _)
  rw [he]
  refine (mul_le_mul_of_nonneg_right hThree (Real.rpow_nonneg hn₀.le _)).trans ?_
  rw [← Real.rpow_add hn₀]
  apply Real.rpow_le_rpow_of_exponent_le hn
  have hlo := hβ.1
  norm_num [eW, xT, xD, eta] at hz ⊢
  linarith

end ChaosF.Proofs
