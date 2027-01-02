module

public import VPFPChaos.Tracking.H4.Close.DNewton
public import VPFPChaos.Tracking.H3.Close.FiniteBase
public import VPFPChaos.Tracking.H2.Close.AsmHk

/-!
# Bounds on the alive event (gap 3)

On the event `{ofReal s < ζ}` (before the stop), the H2 configuration satisfies the non-stopping
bounds: `‖c_i‖ ≤ B`, `‖v_i‖ ≤ N`, and `‖x_i - x_j‖ > N^{-4}`. Hence the source and the flux vector
are bounded by explicit constants, and the regular force is bounded on `‖x‖ ≥ N^{-4}`.

Main declarations: `trkH4d_A_norm_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2

/-- The force `trkH2_A` is bounded by `N^8` off the ball of radius `N^{-4}`. -/
lemma trkH4d_A_norm_le {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (x : Pos)
    (hx : (N : ℝ) ^ (-4 : ℝ) ≤ ‖x‖) :
    ‖trkH2_A φ (trkH2_a N) x‖ ≤ (N : ℝ) ^ 8 := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < trkH2_L N := by
    unfold trkH2_L
    apply Real.log_pos
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_pos 1]
  have ha : 0 < trkH2_a N := Real.rpow_pos_of_pos (div_pos (pow_pos hL 2) hNr) _
  have hA1 := VPFPChaos.Tracking.H2.trkH2_mollifier_toA1 hφ
  have hb := VPFPChaos.Tracking.A1.trkA1_A_norm_bound hA1 ha x
  rw [VPFPChaos.Tracking.H2.trkH2_A_eq_trkA1]
  have hpow : (N : ℝ) ^ (-4 : ℝ) = ((N : ℝ) ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg hNr.le]
    norm_num
  have hN4 : 0 < (N : ℝ) ^ 4 := pow_pos hNr 4
  split_ifs at hb with h
  · refine hb.trans ?_
    have hx2 : ((N : ℝ) ^ 4)⁻¹ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hpow] at hx
      exact pow_le_pow_left₀ (by positivity) hx 2
    have hpos : 0 < ((N : ℝ) ^ 4)⁻¹ ^ 2 := by positivity
    calc (‖x‖ ^ 2)⁻¹ ≤ (((N : ℝ) ^ 4)⁻¹ ^ 2)⁻¹ := inv_anti₀ hpos hx2
      _ = (N : ℝ) ^ 8 := by
        rw [inv_pow, inv_inv, ← pow_mul]
  · exact le_trans hb (by positivity)

end VPFPChaos.Tracking.H4.Close
