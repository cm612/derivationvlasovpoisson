module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: annular force at the long exterior scales (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (Pm xT xD xb)

theorem lngB_ext_shell_scale (P : Pm) (hp : 0 < P.C) (hr : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      (P.CR * likelihoodScale N + 10000 * P.Lc N * N * sc (xT + xD) N ^ 3) *
        (8 * charge N / sc xb N ^ 2) ≤ 1 := by
  let A := P.CR + 10000 * P.C
  obtain ⟨N₀, hN₀⟩ := pth_log_small (8 * A) (110785 * eta) P.mc (by norm_num [eta])
  refine ⟨N₀, fun N hN' hN => ?_⟩
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hadd (e e' : ℝ) : sc e N * sc e' N = sc (e + e') N :=
    (Real.rpow_add hn e e').symm
  have hR3 : sc (xT + xD) N ^ 3 = sc ((xT + xD) * 3) N :=
    (Real.rpow_mul_natCast hn.le _ _).symm
  have hLp : likelihoodScale N = sc (100315 * eta) N := rfl
  let L := logScale N ^ P.mc
  have hL : 1 ≤ L := one_le_pow₀ (st_logScale_one hN)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hpow : (N : ℝ) * sc (xT + xD) N ^ 3 ≤ likelihoodScale N := by
    rw [show (N : ℝ) = sc 1 N from (Real.rpow_one _).symm, hR3, hadd, hLp]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, xD, eta])
  have hq : charge N = sc (-1) N := (Real.rpow_neg_one _).symm
  have hb : sc xb N ^ 2 = sc (xb * 2) N := (Real.rpow_mul_natCast hn.le _ _).symm
  have hF : 8 * charge N / sc xb N ^ 2 = 8 * sc (-(211100 * eta)) N := by
    rw [hq, hb, mul_div_assoc]
    change 8 * ((N : ℝ) ^ (-1 : ℝ) / (N : ℝ) ^ (xb * 2)) = _
    rw [← Real.rpow_sub hn]
    congr 2
    norm_num [xb, eta]
  have hsum :
      P.CR * likelihoodScale N + 10000 * P.Lc N * N * sc (xT + xD) N ^ 3 ≤
        A * L * likelihoodScale N := by
    calc
      _ = P.CR * likelihoodScale N + (10000 * P.C * L) * ((N : ℝ) * sc (xT + xD) N ^ 3) := by
        dsimp only [Pm.Lc, L]
        ring
      _ ≤ (P.CR * L) * likelihoodScale N + (10000 * P.C * L) * likelihoodScale N :=
        add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hr) hL)
          (Real.rpow_nonneg hn.le _)) (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = _ := by dsimp only [A]; ring
  rw [hF]
  calc
    _ ≤ (A * L * likelihoodScale N) * (8 * sc (-(211100 * eta)) N) :=
      mul_le_mul_of_nonneg_right hsum (by unfold sc; positivity)
    _ = (8 * A * L) / (N : ℝ) ^ (110785 * eta) := by
      rw [hLp]
      calc
        _ = (8 * A * L) * (sc (100315 * eta) N * sc (-(211100 * eta)) N) := by ring
        _ = _ := by
          rw [hadd, show 100315 * eta + -(211100 * eta) = -(110785 * eta) by ring]
          unfold sc
          rw [Real.rpow_neg hn.le, ← div_eq_mul_inv]
    _ ≤ 1 / 2 := hN₀ N hN'
    _ ≤ 1 := by norm_num

#print axioms lngB_ext_shell_scale

end ChaosF.Proofs
