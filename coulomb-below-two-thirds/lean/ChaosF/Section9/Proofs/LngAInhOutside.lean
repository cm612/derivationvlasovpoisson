module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.SparseCells
public import ChaosF.Section7.Proofs.PthScales

/-! # Scale comparison for the inherited outside impulse -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9

theorem lngA_inh_outside (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ ε : ℝ, 0 < ε →
      logScale N ^ m * (ε / sc xr N + N * sc (3 * (xT + xD)) N * ε / sc xo N) ≤
        (N : ℝ) ^ (8 / 1000 : ℝ) * (ε / sc eW N) := by
  obtain ⟨N₀, hlog⟩ := pth_log_small 1 (1878 / 1000000) m (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN ε hε
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hpow := hlog N hN₀
  rw [one_mul] at hpow
  have hδ : 0 < (N : ℝ) ^ (1878 / 1000000 : ℝ) := Real.rpow_pos_of_pos hNp _
  have hl : 2 * logScale N ^ m ≤ (N : ℝ) ^ (1878 / 1000000 : ℝ) := by
    linarith [(div_le_iff₀ hδ).mp hpow]
  have hfirst : ε / sc xr N = sc (eW - xr) N * (ε / sc eW N) := by
    unfold sc
    simp only [div_eq_mul_inv, ← Real.rpow_neg hNp.le]
    calc
      _ = ε * ((N : ℝ) ^ (eW - xr) * (N : ℝ) ^ (-eW)) := by
        rw [← Real.rpow_add hNp, show eW - xr + -eW = -xr by ring]
      _ = _ := by ring
  have hsecond : N * sc (3 * (xT + xD)) N * ε / sc xo N =
      sc (1 + 3 * (xT + xD) - xo + eW) N * (ε / sc eW N) := by
    unfold sc
    simp only [div_eq_mul_inv, ← Real.rpow_neg hNp.le]
    calc
      _ = ε * (((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 * (xT + xD))) * (N : ℝ) ^ (-xo)) := by
        rw [Real.rpow_one]
        ring
      _ = ε * ((N : ℝ) ^ (1 + 3 * (xT + xD) - xo + eW) * (N : ℝ) ^ (-eW)) := by
        simp only [← Real.rpow_add hNp]
        congr 2
        ring
      _ = _ := by ring
  have hnorm : 0 ≤ ε / sc eW N := div_nonneg hε.le (Real.rpow_nonneg hNp.le _)
  have h₁ : sc (eW - xr) N ≤ sc (6122 / 1000000) N :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eW, xr, eta])
  have h₂ : sc (1 + 3 * (xT + xD) - xo + eW) N ≤ sc (6122 / 1000000) N :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eW, xT, xD, xo, eta])
  have hlog₀ : 0 ≤ logScale N ^ m := pow_nonneg
    ((zero_le_one : (0 : ℝ) ≤ 1).trans (st_logScale_one hN)) _
  rw [hfirst, hsecond, ← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hnorm
  calc
    _ ≤ logScale N ^ m * (sc (6122 / 1000000) N + sc (6122 / 1000000) N) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hlog₀
    _ = (2 * logScale N ^ m) * sc (6122 / 1000000) N := by ring
    _ ≤ (N : ℝ) ^ (1878 / 1000000 : ℝ) * sc (6122 / 1000000) N :=
      mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hNp.le _)
    _ = _ := by unfold sc; rw [← Real.rpow_add hNp]; norm_num

end ChaosF.Proofs
