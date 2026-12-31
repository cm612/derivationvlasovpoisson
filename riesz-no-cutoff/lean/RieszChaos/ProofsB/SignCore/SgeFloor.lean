module

public import RieszChaos.ProofsB.SignCore.SgeWeightDouble
public import RieszChaos.ProofsB.S4.S4Aux

/-! # Lower bounds at the two admissible scales -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

variable {row : ScalesRow} {N : ℕ} {κ : ℝ}

theorem sge_beta_bounds (hr : IsSignScaleRow row) (hN : 1 ≤ N)
    (hk : 0 ≤ κ) (hk' : κ ≤ predictionKappa) :
    (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ κ * (signBPrime row N / signH row N) ∧
    (N : ℝ) ^ κ * (signBPrime row N / signH row N) ≤ 1 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  unfold signBPrime signH lengthScale
  rw [← Real.rpow_sub hp, ← Real.rpow_add hp]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hn
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb] <;> linarith
  · apply Real.rpow_le_one_of_one_le_of_nonpos hn
    rcases hr with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb, predictionKappa] at hk' ⊢ <;> linarith

theorem sge_link_floor (hr : IsSignScaleRow row) (hN : 1 ≤ N)
    (hk : 0 ≤ κ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N)
    {i k : Fin N} (hik : i ≠ k)
    (hcont : ContinuousOn (fun t => predictionMAt row N (signB row N) Φ s t (Z i) (Z k))
      (Icc 0 (signH row N))) :
    (N : ℝ) ^ (-2 : ℝ) ≤ sgeLabelWeight κ row N Φ s Z s(i,k) := by
  have hh := (signH_pos' row hN).le
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hi : IntervalIntegrable
      (fun t => predictionMAt row N (signB row N) Φ s t (Z i) (Z k))
      volume 0 (signH row N) := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hh]
  have hm := intervalIntegral.integral_mono_on hh
    (intervalIntegrable_const (c := (1:ℝ))) hi
    (fun t _ => predictionM_ge_one row hN (signB_pos' row hN) _ _)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hm
  apply le_trans _ (sge_labelWeight_terms κ hk row hN Φ s Z hik).1
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (div_nonneg hh hp.le))
  unfold signH lengthScale
  conv_rhs => lhs; rhs; rw [← Real.rpow_one (N : ℝ)]
  rw [← Real.rpow_sub hp, ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hn
  rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

#print axioms sge_beta_bounds
#print axioms sge_link_floor
end RieszChaos.ProofsB
