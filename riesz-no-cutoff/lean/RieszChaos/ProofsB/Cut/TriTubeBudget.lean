module

public import RieszChaos.ProofsB.Cut.TriTubeMass
public import RieszChaos.ProofsB.Cut.TriScaleBudget

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- The distinct-edge tube mass is bounded by the exact triangle scale.
The only factors beyond the scale are the declared amplitudes, truncation
radius, and logarithmic shell count. -/
theorem cut_tri_tube_budget_mass {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (D : Pos) {A L V : ℝ}
    (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    let m := signm row N
    let b := signB row N
    let p := predictionP row
    let R := fun W => A * (signRstar row N / m + signH row N ^ 2) +
      (L / m) * predictionRadius row N b W
    (∫⁻ W : Pos in Metric.closedBall (0 : Pos) V,
      cut_tri_velocity_test id (fun _ => D) R W ∂volume) ≤
      ENNReal.ofReal (1600 * ((Nat.log 2 N + 3 : ℕ) + V) *
        (2 * A ^ 2 + (L * (4 : ℝ)^p)^2) * cut_tri_scale row N) := by
  intro m b p R
  let θ := predictionTheta row N b
  let H := A * (signRstar row N / m + signH row N ^ 2)
  let Q := 2 * A ^ 2 + (L * (4 : ℝ)^p)^2
  have hm : 0 < m := signm_pos row hN
  have hb : 0 < b := signB_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hH : 0 < H := by dsimp [H]; positivity [signRstar_pos row hN]
  have hL' : 0 ≤ L / m := div_nonneg hL hm.le
  have h₀ : H ^ 2 + (L / m * (b * (4 : ℝ)^p)) ^ 2 * θ ^ (3 - 4 * p) ≤ Q * cut_tri_scale row N := by
    have he : L / m * (b * (4 : ℝ)^p) = (L * (4 : ℝ)^p) / m * b := by ring
    rw [he]
    exact cut_tri_tube_budget hN A (L * (4 : ℝ)^p)
  have hp : 1 ≤ p := predictionP_one_le hrow
  have hthetaPow : 1 ≤ θ ^ (3 - 4 * p) := by
    rw [← Real.rpow_zero θ]
    exact Real.rpow_le_rpow_of_exponent_ge hθ (predictionTheta_le_one hrow hN) (by linarith)
  have hpow : (2 : ℝ)^p ≤ (4 : ℝ)^p :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
  have hB : (L / m * (b * (2 : ℝ)^p)) ^ 2 ≤ (L / m * (b * (4 : ℝ)^p)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hb.le) hL'
  have h₁ : (H + L / m * (b * (2 : ℝ)^p)) ^ 2 ≤ 2 * (Q * cut_tri_scale row N) := by
    have ha := sq_nonneg (H - L / m * (b * (2 : ℝ)^p))
    have hs := mul_le_mul_of_nonneg_left hthetaPow (sq_nonneg (L / m * (b * (4 : ℝ)^p)))
    nlinarith only [ha, hs, hB, h₀]
  refine (cut_tri_velocity_test_mass hrow hN D hH hL' hV).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h₀' := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (Nat.log 2 N + 3 : ℕ) * (1600 : ℝ) by positivity)
  have h₁' := mul_le_mul_of_nonneg_right h₁ hV
  change (Nat.log 2 N + 3 : ℕ) * (1600 *
    (H ^ 2 + (L / m * (b * (4 : ℝ)^p)) ^ 2 * θ ^ (3 - 4 * p))) +
    800 * (H + L / m * (b * (2 : ℝ)^p)) ^ 2 * V ≤
    1600 * ((Nat.log 2 N + 3 : ℕ) + V) * Q * cut_tri_scale row N
  nlinarith only [h₀', h₁']

end RieszChaos.ProofsB
