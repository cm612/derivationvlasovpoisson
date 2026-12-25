module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! Uniform polynomial bounds for the radii and speed scales of the launch balls. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (xT xf xD xo)

/-- The five launch-ball parameters lie in fixed power ranges for large `N`. -/
theorem lngC_ball_ranges : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
    (sc (-1 / 2) N ≤ 2 * (10 * logScale N * scD N) ∧
      2 * (10 * logScale N * scD N) ≤ sc (-1 / 5) N) ∧
    (sc (-1 / 2) N ≤ 2 * (100 * sc (xT + xf) N) ∧
      2 * (100 * sc (xT + xf) N) ≤ sc (-1 / 5) N) ∧
    (sc (-1 / 2) N ≤ 2 * (100 * sc (xT + xD) N) ∧
      2 * (100 * sc (xT + xD) N) ≤ sc (-1 / 5) N) ∧
    (sc (-1 / 50) N ≤ logScale N ^ 2 ∧ logScale N ^ 2 ≤ sc (1 / 5) N) ∧
    (sc (-1 / 50) N ≤ 20 * sc xo N ∧ 20 * sc xo N ≤ sc (1 / 5) N) := by
  obtain ⟨N₀, hN₀⟩ := pth_log_small 200 (1 / 20) 2 (by norm_num)
  refine ⟨N₀, fun N hlarge hN => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hδ : 0 < sc (1 / 20) N := Real.rpow_pos_of_pos hNpos _
  have hδbound : 200 * logScale N ^ 2 ≤ sc (1 / 20) N :=
    (div_le_one₀ hδ).mp ((hN₀ N hlarge).trans (by norm_num))
  have hbound (c e a b : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 200 * logScale N ^ 2)
      (ha : a ≤ e) (hb : 1 / 20 + e ≤ b) : sc a N ≤ c * sc e N ∧ c * sc e N ≤ sc b N := by
    have he : 0 ≤ sc e N := (Real.rpow_pos_of_pos hNpos _).le
    constructor
    · exact (Real.rpow_le_rpow_of_exponent_le hN1 ha).trans (le_mul_of_one_le_left he hc)
    · calc
        _ ≤ sc (1 / 20) N * sc e N := mul_le_mul_of_nonneg_right (hc'.trans hδbound) he
        _ = sc (1 / 20 + e) N := (Real.rpow_add hNpos _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hb
  have hL : 1 ≤ logScale N := st_logScale_one hN
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL
  have h200 : 200 ≤ 200 * logScale N ^ 2 :=
    le_mul_of_one_le_right (by norm_num) hL2
  have h20L : 20 * logScale N ≤ 200 * logScale N ^ 2 := by
    have hLself : logScale N ≤ logScale N ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (by linarith) hL
    nlinarith only [hLself, hL2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have he : 2 * (10 * logScale N * scD N) = (20 * logScale N) * sc (-1 / 3) N := by
      unfold scD sc
      ring
    rw [he]
    exact hbound _ _ _ _ (by linarith) h20L (by norm_num) (by norm_num)
  · rw [← mul_assoc, show (2 : ℝ) * 100 = 200 by norm_num]
    exact hbound _ _ _ _ (by norm_num) h200 (by norm_num [xT, xf, eta]) (by norm_num [xT, xf, eta])
  · rw [← mul_assoc, show (2 : ℝ) * 100 = 200 by norm_num]
    exact hbound _ _ _ _ (by norm_num) h200 (by norm_num [xT, xD, eta]) (by norm_num [xT, xD, eta])
  · have h := hbound (logScale N ^ 2) 0 (-1 / 50) (1 / 5) hL2 (by nlinarith only [hL2])
      (by norm_num) (by norm_num)
    simpa only [sc, Real.rpow_zero, mul_one] using h
  · exact hbound _ _ _ _ (by norm_num) (by linarith) (by norm_num [xo, eta]) (by norm_num [xo, eta])

end ChaosF.Proofs
