module

public import RieszChaos.ProofsB.Cut.TriRadial

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- Volume of an annulus clipped by the triangle tube with the actual
velocity-dependent switch radius. -/
theorem cut_tri_dynamic_tube_annulus {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (D : Pos) {U A L : ℝ} (hU : U ∈ Icc (0 : ℝ) 1)
    (hA : 0 < A) (hL : 0 ≤ L) :
    let p := predictionP row
    let θ := predictionTheta row N (signB row N)
    let b := signB row N
    volume.real {W : Pos | U / 2 ≤ ‖W‖ ∧ ‖W‖ ≤ U ∧
      ∃ t : ℝ, ‖W + t • D‖ ≤ A + L * predictionRadius row N b W} ≤
      1600 * (A ^ 2 * U + (L * (b * (4 : ℝ) ^ p)) ^ 2 * θ ^ (3 - 4 * p)) := by
  intro p θ b
  let B := L * (b * (4 : ℝ) ^ p)
  let R := A + B * max U θ ^ (-p)
  have hb : 0 < b := signB_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hθ1 : θ ≤ 1 := predictionTheta_le_one hrow hN
  have hp : 1 ≤ p := predictionP_one_le hrow
  have hM : 0 < max U θ := hθ.trans_le (le_max_right _ _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ B * max U θ ^ (-p) :=
    mul_nonneg hB (Real.rpow_nonneg hM.le _)
  have hR : 0 < R := add_pos_of_pos_of_nonneg hA hE
  let S := {W : Pos | ‖W‖ ≤ U ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ R}
  have hsub :
      {W : Pos | U / 2 ≤ ‖W‖ ∧ ‖W‖ ≤ U ∧
        ∃ t : ℝ, ‖W + t • D‖ ≤ A + L * predictionRadius row N b W} ⊆ S := by
    rintro W ⟨hlo, hhi, t, ht⟩
    have hrad := cut_tri_shell_radius hrow hN W hU.2 hlo hhi
    refine ⟨hhi, t, ht.trans ?_⟩
    dsimp [R, B]
    rw [mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrad hL)
  have hfin : volume S ≠ ⊤ := by
    have hball : S ⊆ Metric.closedBall (0 : Pos) U := by
      intro W hW
      simpa [Metric.mem_closedBall] using hW.1
    exact ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
  have hsplit : R ^ 2 * U ≤ 2 * (A ^ 2 * U + B ^ 2 * (U * max U θ ^ (-2 * p))) := by
    have hs : R ^ 2 ≤ 2 * (A ^ 2 + (B * max U θ ^ (-p)) ^ 2) := by
      dsimp [R]
      nlinarith only [sq_nonneg (A - B * max U θ ^ (-p))]
    have hs' := mul_le_mul_of_nonneg_right hs hU.1
    have hpow : (max U θ ^ (-p)) ^ 2 = max U θ ^ (-2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
      congr 1
      ring
    simpa only [mul_pow, hpow, add_mul, mul_assoc, mul_comm (max U θ ^ (-2 * p)) U]
      using hs'
  have hgain := cut_tri_shell_speed_power hθ hθ1 hU.1 hp
  have hg := mul_le_mul_of_nonneg_left hgain (sq_nonneg B)
  calc
    _ ≤ volume.real S := measureReal_mono hsub hfin
    _ ≤ 800 * R ^ 2 * U := cut_tri_clipped_tube_quadratic D hR hU.1
    _ ≤ _ := by linarith [hsplit, hg]

end RieszChaos.ProofsB
