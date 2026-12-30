module

public import RieszChaos.ProofsB.Cut.TriRetainedWeight
public import RieszChaos.ProofsB.Cut.TriVelocityHigh

@[expose] public section

namespace RieszChaos.ProofsB

/-- At high relative speed the retained visit weight and its additional
radius term have a finite pointwise bound on the velocity truncation. -/
theorem cut_tri_retained_high {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (W : Pos) {V Q D : ℝ} (hW : 1 ≤ ‖W‖) (hV : ‖W‖ ≤ V)
    (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    let p := predictionP row
    let b := signB row N
    let f := predictionRho row N b W ^ (-2 * p)
    (1 + ‖W‖) * f * (Q + D * f) ≤
      (1 + V) * ((2 : ℝ)^p)^2 * (Q + D * ((2 : ℝ)^p)^2) := by
  intro p b f
  have hb : 0 < b := signB_pos row hN
  have hr := cut_tri_radius_high_speed hrow hN hW
  let ρ := predictionRho row N b W
  have hρ : 0 < ρ := (predictionTheta_pos row hN hb).trans_le
    (predictionTheta_le_predictionRho hrow hN W)
  have hρp : ρ ^ (-p) ≤ (2 : ℝ)^p :=
    le_of_mul_le_mul_left hr hb
  have he : f = (ρ ^ (-p)) ^ 2 := by
    change ρ ^ (-2 * p) = (ρ ^ (-p)) ^ 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  have hf : 0 ≤ f := Real.rpow_nonneg hρ.le _
  have hf₂ : f ≤ ((2 : ℝ)^p)^2 := by
    rw [he]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hρ.le _) hρp 2
  exact mul_le_mul (mul_le_mul (by linarith) hf₂ hf (by linarith [norm_nonneg W]))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf₂ hD))
    (add_nonneg hQ (mul_nonneg hD hf)) (mul_nonneg (by linarith [hW.trans hV]) (sq_nonneg _))

end RieszChaos.ProofsB
