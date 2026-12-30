module

public import RieszChaos.ProofsB.Dense.DiagonalTime
public import RieszChaos.ProofsB.KernelGeometry

/-! # The remaining time and velocity integral for a diagonal block -/

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.Proofs Set MeasureTheory Metric Filter
open scoped Interval

/-- The time-and-relative-velocity part of the diagonal estimate is
bounded by a constant times ξ² log m. The additional t ξ⁵ prefactor in
the matrix estimate comes from the kinetic convolution and score. -/
theorem dense_diagonal_velocity_log (m ξ t : ℝ) (hm : 2≤m)
    (hξ : 0<ξ) (hξ1 : ξ≤1) (ht : 0≤t) (ht' : t≤1) :
    (∫ w in ball (0:Pos) (4*ξ), (∫ s in 0..t, ((m^4)⁻¹+s*‖w‖)⁻¹)
      ∂(volume : Measure Pos)) ≤ 224*Real.pi*ξ^2*Real.log m := by
  let V := ball (0:Pos) (4*ξ)
  let d := (m^4)⁻¹
  have hmp : 0<m := by linarith only [hm]
  have hd : 0<d := by dsimp [d]; positivity
  have hln : 0≤Real.log m := Real.log_nonneg (by linarith only [hm])
  have hIR : IntegrableOn (fun w : Pos=> ‖w‖ ^ (-1:ℝ)) V := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
      (by rw [finrank_euclideanSpace_fin]; norm_num) ?_ (measurable_norm.pow_const _).aestronglyMeasurable
    exact Eventually.of_forall fun w=>by
      rw [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hIR' : IntegrableOn (fun w : Pos=> (7*Real.log m)*‖w‖⁻¹) V := by
    simpa only [IntegrableOn,Real.rpow_neg_one] using hIR.const_mul (7*Real.log m)
  have hnonneg (w : Pos) : 0 ≤ ∫ s in 0..t, (d+s*‖w‖)⁻¹ := by
    apply intervalIntegral.integral_nonneg ht
    intro q hq
    exact inv_nonneg.mpr (add_nonneg hd.le (mul_nonneg hq.1 (norm_nonneg _)))
  change (∫ w in V, (∫ s in 0..t, (d+s*‖w‖)⁻¹)) ≤ _
  calc
    _ ≤ ∫ w in V, (7*Real.log m)*‖w‖⁻¹ := by
      apply integral_mono_of_nonneg (ae_of_all _ hnonneg) hIR'
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        (volume.restrict V).ae_ne (0:Pos)] with w hw hw₀
      have hw' : ‖w‖≤4 := by
        have hh : ‖w‖<4*ξ := by simpa only [V,mem_ball,dist_zero_right] using hw
        linarith only [hh,hξ1]
      simpa only [d,div_eq_mul_inv] using dense_diagonal_time_log m ‖w‖ t hm
        (norm_pos_iff.mpr hw₀) hw' ht ht'
    _ = _ := by
      have H := RieszChaos.Geometry.integral_ball_rpow_norm (q := 1) (r := 4*ξ) (by norm_num) (by norm_num)
        (by positivity)
      rw [integral_const_mul]
      simp only [Real.rpow_neg_one] at H
      rw [show V=ball (0:Pos) (4*ξ) from rfl,H]
      norm_num [Real.rpow_natCast]
      ring

end RieszChaos.ProofsB
