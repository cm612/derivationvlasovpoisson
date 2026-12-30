module

public import RieszChaos.ProofsB.Cut.TriScaleBudget

@[expose] public section

namespace RieszChaos.ProofsB

/-- Both retained-velocity contributions match the exact E2 scale. -/
theorem cut_tri_mixed_scale {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (L : ℝ) :
    let b := signB row N
    let m := signm row N
    let θ := predictionTheta row N b
    let E := (L / m * b)^2
    E ≤ L^2 * cut_tri_scale row N ∧
      E * θ ^ (3 - 4 * predictionP row) ≤ L^2 * cut_tri_scale row N := by
  intro b m θ E
  have hb : 0 < b := signB_pos row hN
  have hm : 0 < m := signm_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hp : 1 ≤ predictionP row := predictionP_one_le hrow
  have hθpow : 1 ≤ θ ^ (3 - 4 * predictionP row) := by
    rw [← Real.rpow_zero θ]
    exact Real.rpow_le_rpow_of_exponent_ge hθ (predictionTheta_le_one hrow hN) (by linarith)
  have he : E * θ ^ (3 - 4 * predictionP row) =
      L ^ 2 * (b ^ 2 * θ ^ (3 - 4 * predictionP row) / m ^ 2) := by
    dsimp [E]
    ring
  have hq : b ^ 2 * θ ^ (3 - 4 * predictionP row) / m ^ 2 ≤ cut_tri_scale row N := by
    have hR := sq_nonneg (signRstar row N / m)
    have hh := pow_nonneg (signH_pos row hN).le 4
    have hK := Real.rpow_nonneg (div_nonneg hb.le hm.le) (3 / (1 + predictionP row))
    change _ ≤ signH row N ^ 4 + (signRstar row N / m)^2 + _ + (b/m) ^ (3 / (1 + predictionP row))
    linarith
  have hs := mul_le_mul_of_nonneg_left hq (sq_nonneg L)
  rw [← he] at hs
  exact ⟨(by
    have h := mul_le_mul_of_nonneg_left hθpow (show 0 ≤ E from sq_nonneg _)
    simpa only [mul_one] using h.trans hs), hs⟩

end RieszChaos.ProofsB
