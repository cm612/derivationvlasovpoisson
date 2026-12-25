module

public import ChaosF.Section7.Proofs.ArrTubeCatalogue

/-! # Uniform cost of enlarging the receiver tube -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

/-- Tripling both radii only changes the constant. When the radius
crosses the short-tube threshold, the minimum velocity volume is
already bounded below by a positive constant. -/
theorem hat_tests_tube_vol_three {N : ℕ} (y u : ℝ)
    (hτ : 0 < scTau N) (hy : 0 ≤ y) (hu : y/scTau N ≤ u) :
    arr_tube_vol N (3*y) (3*u) ≤ 2187*arr_tube_vol N y u := by
  have hu0 : 0 ≤ u := (div_nonneg hy hτ.le).trans hu
  have hmin : min 1 ((3*u)^4) ≤ 81*min 1 (u^4) := by
    by_cases h : u^4 ≤ 1
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans_eq (by ring)
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (by norm_num)
  unfold arr_tube_vol
  by_cases hyτ : y ≤ scTau N
  · rw [ite_eq_left hyτ]
    by_cases hyτ' : 3*y ≤ scTau N
    · rw [ite_eq_left hyτ']
      calc
        _ ≤ scTau N*(3*y)^2*(81*min 1 (u^4)) := mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = 729*(scTau N*y^2*min 1 (u^4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · rw [ite_eq_right hyτ']
      have h1 : (1:ℝ)/3 ≤ u := by
        apply le_trans _ hu
        exact (le_div_iff₀ hτ).mpr (by linarith)
      have h2 : (1:ℝ)/81 ≤ min 1 (u^4) := le_min (by norm_num)
        ((show (1:ℝ)/81 = ((1:ℝ)/3)^4 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) h1 4))
      calc
        _ = 27*y^2*y := by ring
        _ ≤ 27*y^2*scTau N := mul_le_mul_of_nonneg_left hyτ (by positivity)
        _ = 2187*(scTau N*y^2*((1:ℝ)/81)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
  · have hyτ' : ¬3*y ≤ scTau N := by linarith
    rw [ite_eq_right hyτ,ite_eq_right hyτ']
    exact (show (3*y)^3 = 27*y^3 by ring).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end ChaosF.Proofs
