module

public import RieszChaos.ProofsB.Dense.DiagonalVelocity
public import RieszChaos.ProofsB.Dense.FrameConvolution

/-! # Lebesgue-integral diagonal budget, ready for a compressed block -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Metric Set Filter
open scoped ENNReal Interval

/-- Nonnegative Tonelli form of the time/velocity integral. -/
theorem dense_diagonal_velocity_lintegral (m ξ t : ℝ) (hm : 2≤m)
    (hξ : 0<ξ) (hξ1 : ξ≤1) (ht : 0≤t) (ht' : t≤1) :
    (∫⁻ w in ball (0:Pos) (4*ξ), ∫⁻ h in Ioc (0:ℝ) t,
      ENNReal.ofReal (((m^4)⁻¹+h*‖w‖)⁻¹)) ≤
      ENNReal.ofReal (224*Real.pi*ξ^2*Real.log m) := by
  let d := (m^4)⁻¹
  let ν := volume.restrict (Ioc (0:ℝ) t)
  let μ := volume.restrict (ball (0:Pos) (4*ξ))
  let F (w : Pos) (s : ℝ) := (d+s*‖w‖)⁻¹
  have hd : 0<d := by
    dsimp [d]
    have : 0<m := by linarith
    positivity
  have hF (w : Pos) (s : ℝ) (hs : s∈Ioc (0:ℝ) t) : 0≤F w s ∧ F w s≤d⁻¹ := by
    have H : d≤d+s*‖w‖ := le_add_of_nonneg_right (mul_nonneg hs.1.le (norm_nonneg _))
    exact ⟨inv_nonneg.mpr (hd.le.trans H), inv_anti₀ hd H⟩
  have hI (w : Pos) : Integrable (F w) ν := by
    apply (integrable_const d⁻¹).mono' (show Measurable (F w) by unfold F; fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (hF w s hs).1]
    exact (hF w s hs).2
  let G (w : Pos) := ∫ s,F w s ∂ν
  have hnn (w : Pos) : 0≤G w := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (hF w s hs).1)
  have hG (w : Pos) : G w≤t*d⁻¹ := by
    calc
      _ ≤ ∫ _s : ℝ,d⁻¹ ∂ν := integral_mono_ae (hI w) (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (hF w s hs).2)
      _ = _ := by
        unfold ν
        rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left ht]
  have hM : StronglyMeasurable (fun p : Pos × ℝ => F p.1 p.2) :=
    (show Measurable (fun p : Pos × ℝ => F p.1 p.2) by unfold F; fun_prop).stronglyMeasurable
  letI : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hIG : Integrable G μ := by
    apply (integrable_const (t*d⁻¹)).mono' (hM.integral_prod_right' (ν:=ν)).aestronglyMeasurable
    exact ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hnn w)]; exact hG w
  have hEq (w : Pos) : (∫⁻ s,ENNReal.ofReal (F w s) ∂ν) = ENNReal.ofReal (G w) :=
    (ofReal_integral_eq_lintegral_ofReal (hI w) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (hF w s hs).1)).symm
  change (∫⁻ w, (∫⁻ s,ENNReal.ofReal (F w s) ∂ν) ∂μ) ≤ _
  simp_rw [hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hIG (ae_of_all _ hnn)]
  apply ENNReal.ofReal_le_ofReal
  have H (w : Pos) : G w = ∫ s in 0..t,(d+s*‖w‖)⁻¹ := by
    rw [intervalIntegral.integral_of_le ht]
  simp_rw [H]
  exact dense_diagonal_velocity_log m ξ t hm hξ hξ1 ht ht'

end RieszChaos.ProofsB
