module

public import RieszChaos.ProofsB.Cut.TriGeometry

@[expose] public section

namespace RieszChaos.ProofsB

/-- On a bounded relative-velocity region the saturated speed is bounded
below by the norm divided by the corresponding saturation denominator. -/
theorem cut_tri_rho_lower (row : ScalesRow) (N : ℕ) (W : Pos)
    {V : ℝ} (hV : ‖W‖ ≤ V) :
    ‖W‖ / Real.sqrt (1 + V ^ 2) ≤ predictionRho row N (signB row N) W := by
  have hV0 := (norm_nonneg W).trans hV
  have hV2 := pow_le_pow_left₀ (norm_nonneg W) hV 2
  have hS : 0 < Real.sqrt (1 + V ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS2 := Real.sq_sqrt (show 0 ≤ 1 + V ^ 2 by positivity)
  unfold predictionRho
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  rw [div_pow, hS2]
  calc
    _ ≤ ‖W‖ ^ 2 / (1 + ‖W‖ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Inverse-power version of the switch radius. The dependence on the
velocity truncation is explicit. -/
theorem cut_tri_radius_le_inverse_speed {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {W : Pos} {V : ℝ} (hW : 0 < ‖W‖) (hV : ‖W‖ ≤ V) :
    predictionRadius row N (signB row N) W ≤
      (signB row N * (Real.sqrt (1 + V ^ 2)) ^ (predictionP row)) *
        ‖W‖ ^ (-predictionP row) := by
  let S := Real.sqrt (1 + V ^ 2)
  let p := predictionP row
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hp : 0 ≤ p := (predictionP_pos hrow).le
  have h := Real.rpow_le_rpow_of_nonpos (div_pos hW hS)
    (cut_tri_rho_lower row N W hV) (neg_nonpos.mpr hp)
  unfold predictionRadius
  change signB row N * predictionRho row N (signB row N) W ^ (-p) ≤
    (signB row N * S ^ p) * ‖W‖ ^ (-p)
  calc
    _ ≤ signB row N * (‖W‖ / S) ^ (-p) :=
      mul_le_mul_of_nonneg_left h (signB_pos row hN).le
    _ = _ := by
      rw [Real.div_rpow hW.le hS.le, Real.rpow_neg hS.le, div_inv_eq_mul]
      ring

/-- Instantiate the repeated-edge speed bound at the actual switch. -/
theorem cut_tri_switch_repeated_speed {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (z z' : Phase) {u R H C V : ℝ}
    (hu : 20 * signm row N ≤ u) (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hV : ‖velocity z - velocity z'‖ ≤ V)
    (hpred : ‖position z - position z' + u • (velocity z - velocity z')‖ ≤ C * (R + u * H))
    (hs : switchS row N z z' = 1) :
    ‖velocity z - velocity z'‖ ≤
      4 * C * (R / signm row N + H) +
        (4 * (3 * (signB row N * (Real.sqrt (1 + V ^ 2)) ^ (predictionP row))) /
          signm row N) ^ (1 / (1 + predictionP row)) := by
  obtain ⟨τ, hτ, hs⟩ := cut_tri_switch_relation hN z z' hs
  apply cut_tri_repeated_speed (signm_pos row hN) hu hτ hR hH hC
    (by have := (signB_pos row hN).le; positivity) (predictionP_pos hrow).le hpred
  intro hW
  calc
    _ ≤ 3 * predictionRadius row N (signB row N) (velocity z - velocity z') := hs
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cut_tri_radius_le_inverse_speed hrow hN hW hV) (by norm_num)

end RieszChaos.ProofsB
