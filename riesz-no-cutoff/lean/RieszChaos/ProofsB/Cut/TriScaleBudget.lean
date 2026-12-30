module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.TriVelocityHigh

@[expose] public section

namespace RieszChaos.ProofsB

/-- Repeated-edge speed is compared to the switch time scale in both rows. -/
theorem cut_tri_Rstar_le_m {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signRstar row N ≤ signm row N := by
  have he : -(row.Rstar : ℝ) ≤ -(row.m : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) he

/-- The two squared tube-radius contributions are bounded by the exact
triangle scale, with the explicit loss from their two amplitudes. -/
theorem cut_tri_tube_budget {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    (A L : ℝ) :
    let m := signm row N
    let b := signB row N
    let θ := predictionTheta row N b
    (A * (signRstar row N / m + signH row N ^ 2)) ^ 2 +
      (L / m * b) ^ 2 * θ ^ (3 - 4 * predictionP row) ≤
        (2 * A ^ 2 + L ^ 2) * cut_tri_scale row N := by
  intro m b θ
  have hm := signm_pos row hN
  have hb := signB_pos row hN
  have hθ := predictionTheta_pos row hN hb
  let x := signRstar row N / m
  let y := signH row N ^ 2
  let Q := b ^ 2 * θ ^ (3 - 4 * predictionP row) / m ^ 2
  let K := (b / m) ^ (3 / (1 + predictionP row))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hK : 0 ≤ K := Real.rpow_nonneg (div_nonneg hb.le hm.le) _
  have hscale : cut_tri_scale row N = x ^ 2 + y ^ 2 + Q + K := by
    dsimp [cut_tri_scale, x, y, Q, K]
    ring
  have h₀ : (x + y)^2 ≤ 2 * (x^2 + y^2) := by nlinarith only [sq_nonneg (x-y)]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg A)
  have h₂ : (L / m * b) ^ 2 * θ ^ (3 - 4 * predictionP row) = L ^ 2 * Q := by
    dsimp [Q]
    ring
  rw [h₂, hscale]
  change (A * (x + y)) ^ 2 + L ^ 2 * Q ≤ _
  rw [mul_pow]
  have hA := mul_nonneg (sq_nonneg A) (add_nonneg hQ hK)
  have hL := mul_nonneg (sq_nonneg L) (add_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) hK)
  nlinarith only [h₁, hA, hL]

end RieszChaos.ProofsB
