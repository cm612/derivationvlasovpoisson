module

public import RieszChaos.ProofsB.Cut.TreeForceLipschitz

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- Each scaled force correction between two predictors is bounded by
one reference interaction weight times the actual separation. The
reference weight is integrated over the whole prediction interval. -/
theorem cut_tree_scaled_force_integral
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {l : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N) (hl : 0 < l) (hlh : l ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N l 1)
    {p q q' : ℝ → Phase} {ε δ u : ℝ} (hu : u ∈ Icc 0 (signH row N))
    (hδ : 0 ≤ δ) (hε : signBPrime row N * ε * (predictionP row + 1) ≤ l / 2)
    (hq : ∀ r ∈ Icc 0 (signH row N), ‖q r - p r‖ ≤ ε)
    (hq' : ∀ r ∈ Icc 0 (signH row N), ‖q' r - p r‖ ≤ ε)
    (hdist : ∀ r ∈ Icc 0 (signH row N), ‖q r - q' r‖ ≤ δ)
    (hm : ContinuousOn (fun r => predictionMScaled row N l (signBPrime row N) (signH row N) (p r))
      (Icc 0 (signH row N))) :
    let F := scaledPredictionQ α χ row N l (signBPrime row N) (signH row N)
    let M := fun r => predictionMScaled row N l (signBPrime row N) (signH row N) (p r)
    (ContinuousOn (fun r => F (q r) - F (q' r)) (Icc 0 u)) →
    ‖∫ r in (0 : ℝ)..u, (F (q r) - F (q' r))‖ ≤
      9 * (hQ.C 1) * signH row N * (∫ r in (0 : ℝ)..signH row N, M r) * δ := by
  intro F M hf
  let h := signH row N
  let B := 9 * (hQ.C 1) * h
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (hQ.C_nonneg 1)) (signH_pos'' row hN).le
  have hM (r : ℝ) : 0 ≤ M r := by
    dsimp [M, predictionMScaled, predictionM]
    have hpos := predictionRadius_pos row hN hl
      ((signBPrime row N / signH row N : ℝ) • (p r).2)
    exact add_nonneg zero_le_one (Real.rpow_nonneg (add_nonneg hpos.le (norm_nonneg _)) _)
  have hpt (r : ℝ) (hr : r ∈ Icc 0 h) : ‖F (q r) - F (q' r)‖ ≤ B * M r * δ :=
    (cut_tree_scaled_force_lipschitz hχ hrow hd hN hl hlh hQ hε (hq r hr) (hq' r hr)).trans
      (mul_le_mul_of_nonneg_left (hdist r hr) (mul_nonneg hB (hM r)))
  have hi : IntervalIntegrable (fun r => ‖F (q r) - F (q' r)‖) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hu.1] using hf.norm
  have hmB : IntervalIntegrable (fun r => B * M r * δ) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show 0 ≤ h from hu.1.trans hu.2)]
    exact (hm.const_mul B).mul_const δ
  calc
    _ ≤ ∫ r in (0 : ℝ)..u, ‖F (q r) - F (q' r)‖ := intervalIntegral.norm_integral_le_integral_norm hu.1
    _ ≤ ∫ r in (0 : ℝ)..u, B * M r * δ := by
      refine intervalIntegral.integral_mono_on hu.1 hi (hmB.mono_set ?_) ?_
      · rw [uIcc_of_le hu.1, uIcc_of_le (hu.1.trans hu.2)]
        exact Icc_subset_Icc_right hu.2
      · intro r hr
        exact hpt r (Icc_subset_Icc_right hu.2 hr)
    _ ≤ ∫ r in (0 : ℝ)..h, B * M r * δ :=
      intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
        (ae_of_all _ fun r => mul_nonneg (mul_nonneg hB (hM r)) hδ) hmB
    _ = _ := by rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

end RieszChaos.ProofsB
