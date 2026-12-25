module

public import ChaosF.Section7.Proofs.PthPropTime

/-! # Size of the matrix contribution in error propagation -/

@[expose] public section

namespace ChaosF.Proofs

open S7

private lemma pth_prop_matrix_base {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hh : L.I.h ≤ sch1 N) (hd : scd1 N ≤ L.I.d) :
    L.I.h + a0 L.I.d N ≤ 3 * (N : ℝ) ^ (-219462 * eta) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hd₀ : 0 < scd1 N := Real.rpow_pos_of_pos hn _
  let U := (N : ℝ) ^ (-219462 * eta)
  have h₁ : L.I.h ≤ U := hh.trans (by
    apply Real.rpow_le_rpow_of_exponent_le hN₁
    norm_num [eta])
  have h₂ : scD N * likelihoodScale N ^ (1 / 3 : ℝ) ≤ U := by
    rw [scD, likelihoodScale, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hN₁
    norm_num [eta]
  have h₃ : charge N / L.I.d ^ 2 ≤ U := by
    calc
      _ ≤ charge N / scd1 N ^ 2 := div_le_div_of_nonneg_left
        (by unfold charge; positivity) (pow_pos hd₀ _) (pow_le_pow_left₀ hd₀.le hd _)
      _ = U := by
        rw [charge, ← Real.rpow_neg_one, scd1, powScale,
          ← Real.rpow_mul_natCast hn.le, ← Real.rpow_sub hn]
        unfold U
        congr 1
        norm_num [eta]
  unfold a0
  linarith

theorem pth_prop_matrix_scale {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (hlevel : L.Outer ∨ L.InnerL) :
    L.Ltime * (N * scTau N ^ 3 * (L.I.h ^ 3 * (charge N / L.I.d ^ 3) *
      (L.I.h + a0 L.I.d N))) ≤ 3 * tiny L (1 / 100) := by
  obtain ⟨ht, hth, _, _, hh, hd⟩ := pth_prop_time hN L hlevel
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hh₀ := ht.le.trans hth
  have hd₀ : 0 < scd1 N := Real.rpow_pos_of_pos hn _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hsum : 0 ≤ L.I.h + a0 L.I.d N := by
    unfold a0
    exact add_nonneg hh₀ (add_nonneg
      (mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg (Real.rpow_nonneg hn.le _) _))
      (div_nonneg hq (sq_nonneg _)))
  let U := (N : ℝ) ^ (-219462 * eta)
  have hU : 0 ≤ U := Real.rpow_nonneg hn.le _
  have hq₀ := div_nonneg hq (pow_nonneg (hd₀.le.trans hd) 3)
  have hq₁ : charge N / L.I.d ^ 3 ≤ charge N / scd1 N ^ 3 :=
    div_le_div_of_nonneg_left hq (pow_pos hd₀ _) (pow_le_pow_left₀ hd₀.le hd _)
  have hs : L.I.h ^ 3 * (charge N / L.I.d ^ 3) * (L.I.h + a0 L.I.d N) ≤
      sch1 N ^ 3 * (charge N / scd1 N ^ 3) * (3 * U) :=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ hh₀ hh _) hq₁ hq₀
      (pow_nonneg (hh₀.trans hh) _)) (pth_prop_matrix_base hN L hh hd) hsum
      (mul_nonneg (pow_nonneg (hh₀.trans hh) _) (div_nonneg hq (pow_nonneg hd₀.le _)))
  have hfactor : (N : ℝ) * scTau N ^ 3 * (L.I.h ^ 3 * (charge N / L.I.d ^ 3) *
      (L.I.h + a0 L.I.d N)) ≥ 0 :=
    mul_nonneg (mul_nonneg hn.le (pow_nonneg hτ _)) (mul_nonneg (mul_nonneg (pow_nonneg hh₀ _) hq₀) hsum)
  calc
    _ ≤ L.I.h * (N * scTau N ^ 3 * (L.I.h ^ 3 * (charge N / L.I.d ^ 3) *
        (L.I.h + a0 L.I.d N))) := mul_le_mul_of_nonneg_right hth hfactor
    _ ≤ L.I.h * (N * scTau N ^ 3 * (sch1 N ^ 3 * (charge N / scd1 N ^ 3) * (3 * U))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (mul_nonneg hn.le (pow_nonneg hτ _))) hh₀
    _ = (3 * L.I.h) * ((N : ℝ) * scTau N ^ 3 * (sch1 N ^ 3 * (charge N / scd1 N ^ 3) * U)) := by ring
    _ ≤ (3 * L.I.h) * ((N : ℝ) ^ (-(1 / 100 : ℝ)) * likelihoodScale N) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hh₀)
      unfold scTau sch1 scd1 powScale charge U likelihoodScale
      rw [← Real.rpow_neg_one]
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      simp only [← Real.rpow_mul_natCast hn.le, ← Real.rpow_sub hn, ← Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])
    _ = _ := by unfold tiny; ring

end ChaosF.Proofs
