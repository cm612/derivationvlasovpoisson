module

public import RieszChaos.ProofsB.Cut.TriTubeBudget

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- In the mixed triangle the retained visit contributes an additional
squared tube radius. Keep that radius explicit for integration against
the second inverse-speed weight. -/
theorem cut_tri_mixed_tube_budget {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (D S : Pos) {A L V : ℝ}
    (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    let m := signm row N
    let b := signB row N
    let p := predictionP row
    let B := fun W => predictionRadius row N b W
    let R := fun W => A * (signRstar row N / m + signH row N ^ 2) + (L / m) * (B S + B W)
    (∫⁻ W : Pos in Metric.closedBall (0 : Pos) V,
      cut_tri_velocity_test id (fun _ => D) R W ∂volume) ≤
      ENNReal.ofReal (3200 * ((Nat.log 2 N + 3 : ℕ) + V) *
        ((2 * A ^ 2 + (L * (4 : ℝ)^p)^2) * cut_tri_scale row N + ((L / m) * B S)^2)) := by
  intro m b p B R
  let θ := predictionTheta row N b
  let H := A * (signRstar row N / m + signH row N ^ 2)
  let E := (L / m) * B S
  let Q := (2 * A ^ 2 + (L * (4 : ℝ)^p)^2) * cut_tri_scale row N
  have hm : 0 < m := signm_pos row hN
  have hb : 0 < b := signB_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hH : 0 < H := by dsimp [H]; positivity [signRstar_pos row hN]
  have hL' : 0 ≤ L / m := div_nonneg hL hm.le
  have hE : 0 ≤ E :=
    mul_nonneg hL' (predictionRadius_pos row hN hb S).le
  have hR : R = fun W => H + E + (L / m) * B W := by
    funext W
    dsimp [R, H, E]
    ring
  have h₀ : H ^ 2 + (L / m * (b * (4 : ℝ)^p)) ^ 2 * θ ^ (3 - 4 * p) ≤ Q := by
    rw [show L / m * (b * (4 : ℝ)^p) = (L * (4 : ℝ)^p) / m * b by ring]
    exact cut_tri_tube_budget hN A (L * (4 : ℝ)^p)
  have hT : 0 ≤ (L / m * (b * (4 : ℝ)^p)) ^ 2 * θ ^ (3 - 4 * p) := by positivity
  have h₀' : (H + E) ^ 2 + (L / m * (b * (4 : ℝ)^p)) ^ 2 * θ ^ (3 - 4 * p) ≤ 2 * (Q + E^2) := by
    nlinarith only [sq_nonneg (H - E), h₀, hT]
  have hp : 1 ≤ p := predictionP_one_le hrow
  have hthetaPow : 1 ≤ θ ^ (3 - 4 * p) := by
    rw [← Real.rpow_zero θ]
    exact Real.rpow_le_rpow_of_exponent_ge hθ (predictionTheta_le_one hrow hN) (by linarith)
  have hpow : (2 : ℝ)^p ≤ (4 : ℝ)^p :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
  have hB : (L / m * (b * (2 : ℝ)^p)) ^ 2 ≤ (L / m * (b * (4 : ℝ)^p)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hb.le) hL'
  have h₁ : (H + E + L / m * (b * (2 : ℝ)^p)) ^ 2 ≤ 4 * (Q + E ^ 2) := by
    have ha := sq_nonneg (H + E - L / m * (b * (2 : ℝ)^p))
    have hs := mul_le_mul_of_nonneg_left hthetaPow (sq_nonneg (L / m * (b * (4 : ℝ)^p)))
    nlinarith only [ha, hs, hB, h₀']
  rw [hR]
  refine (cut_tri_velocity_test_mass hrow hN D (add_pos_of_pos_of_nonneg hH hE) hL' hV).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have ha := mul_le_mul_of_nonneg_left h₀' (show 0 ≤ (Nat.log 2 N + 3 : ℕ) * (1600 : ℝ) by positivity)
  have hb' := mul_le_mul_of_nonneg_right h₁ hV
  change (Nat.log 2 N + 3 : ℕ) * (1600 *
    ((H + E) ^ 2 + (L / m * (b * (4 : ℝ)^p)) ^ 2 * θ ^ (3 - 4 * p))) +
    800 * (H + E + L / m * (b * (2 : ℝ)^p)) ^ 2 * V ≤
    3200 * ((Nat.log 2 N + 3 : ℕ) + V) * (Q + E ^ 2)
  nlinarith only [ha,hb']

end RieszChaos.ProofsB
