module
public import ChaosF.Setting.Scales
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open scoped ENNReal

theorem restore_log_scale (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : BetaRange β) :
    Real.logb 2 ((2*scRho N)/coreRadius β N)+2 ≤ ((Real.log 2)⁻¹+2)*logScale N := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₀ : (0:ℝ) < N := by linarith
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos h₀ _
  have hρ' : scRho N ≤ 1 := by
    unfold scRho powScale
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eta] : ((-565751:ℤ):ℝ)*eta ≤ 0)).trans_eq (Real.rpow_zero _)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos h₀ _
  have he : (N:ℝ)⁻¹ ≤ coreRadius β N := by
    rw [←Real.rpow_neg_one,coreRadius]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [hβ.2])
  have hh : (2*scRho N) / coreRadius β N ≤ 2*(N:ℝ) := by
    refine (div_le_div_of_nonneg_right (by linarith [hρ'] : 2*scRho N ≤ 2) hε.le).trans ?_
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (inv_pos.mpr h₀) he
    have hh' : 2/coreRadius β N ≤ 2*(N:ℝ) := by simpa only [div_inv_eq_mul] using hh
    linarith
  have hlog : Real.log ((2*scRho N) / coreRadius β N) ≤ logScale N :=
    Real.log_le_log (div_pos (by positivity : 0 < 2*scRho N) hε) hh
  have hL : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    have h : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hfour : Real.log 4 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_four_eq] at hfour
    linarith [Real.log_two_gt_d9]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2L : (2:ℝ) ≤ 2*logScale N := by linarith
  unfold Real.logb
  calc
    _ ≤ logScale N / Real.log 2 + 2 :=
      add_le_add (div_le_div_of_nonneg_right hlog hlog2.le) le_rfl
    _ ≤ logScale N / Real.log 2 + 2*logScale N := add_le_add le_rfl h2L
    _ = _ := by rw [div_eq_mul_inv]; ring

end ChaosF.S6
