module
public import ChaosF.Section6.Proofs.RestoreCutoffVariation
public import CoulombCutoff.Infra.Potential.LocalIntegrability

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric
open CoulombCutoff (Pos)
open scoped ENNReal

/-- The radial sliding window has uniformly small three-dimensional
mass on a transition ball, even for arbitrarily steep profiles. -/
theorem restore_sliding_volume (f : ℝ → ℝ) (hf : Continuous f) (hm : Antitone f)
    (h0 : ∀ r, 0 ≤ f r) (h1 : ∀ r, f r ≤ 1) (d R : ℝ) (hd : 0 ≤ d) (hR : 0 < R) :
    (∫⁻ x : Pos, ENNReal.ofReal ((ball (0:Pos) R).indicator
      (fun y => f (‖y‖-d)-f (‖y‖+d)) x)) ≤ ENNReal.ofReal (8*Real.pi*R^2*d) := by
  classical
  let g (r : ℝ) := f (r-d)-f (r+d)
  have hg : Continuous g :=
    (hf.comp (continuous_id.sub continuous_const)).sub (hf.comp (continuous_id.add continuous_const))
  have hg₀ (r : ℝ) : 0 ≤ g r := sub_nonneg.mpr (hm (by linarith))
  let V := ball (0:Pos) R
  have hV : MeasurableSet V := measurableSet_ball
  have hi : Integrable (V.indicator (fun x => g ‖x‖)) volume := by
    apply (integrable_indicator_iff hV).mpr
    refine Integrable.mono' (integrableOn_const (C:= (1:ℝ)) measure_ball_ne_top)
      (hg.comp continuous_norm).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (hg₀ _)]
    unfold g
    linarith [h1 (‖x‖-d),h0 (‖x‖+d)]
  have hnon (x : Pos) : 0 ≤ V.indicator (fun z => g ‖z‖) x := by
    rw [indicator_apply]
    split_ifs
    · exact hg₀ _
    · exact le_rfl
  change (∫⁻ x : Pos, ENNReal.ofReal (V.indicator (fun y => g ‖y‖) x)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnon)]
  apply ENNReal.ofReal_le_ofReal
  have h1' : (∫ x : Pos, V.indicator (fun y => g ‖y‖) x) =
      ∫ x : Pos, (Iio R).indicator g ‖x‖ := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : ‖x‖ < R <;> simp [V,Metric.mem_ball,dist_zero_right,hx]
  have h2 := integral_fun_norm_addHaar (E := Pos) (volume : Measure Pos) ((Iio R).indicator g)
  have h3 : (∫ r in Ioi (0:ℝ), r^(Module.finrank ℝ Pos-1) • (Iio R).indicator g r) =
      ∫ r in 0..R, r^2*g r := by
    rw [show Module.finrank ℝ Pos = 3 from finrank_euclideanSpace_fin]
    rw [intervalIntegral.integral_of_le hR.le,←integral_indicator measurableSet_Ioi,
      ←integral_indicator measurableSet_Ioc]
    have hne : ∀ᵐ r : ℝ, r ≠ R := by simp [ae_iff]
    refine integral_congr_ae ?_
    filter_upwards [hne] with r hr
    by_cases h₀r : 0 < r
    · by_cases h₁r : r < R
      · simp [h₀r,h₁r,h₁r.le,smul_eq_mul]
      · have hlt : ¬r ≤ R := fun hle => h₁r (lt_of_le_of_ne hle hr)
        simp [h₀r,h₁r,hlt]
    · simp [h₀r]
  have h4 : (volume : Measure Pos).real (ball 0 1) = 4*Real.pi/3 := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  rw [h1',h2,h3,h4]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul]
  have hI : (∫ r in 0..R, r^2*g r) ≤ R^2*(2*d) := by
    calc
      _ ≤ ∫ r in 0..R, R^2*g r := intervalIntegral.integral_mono_on hR.le
        ((continuous_id.pow 2 |>.mul hg).intervalIntegrable _ _)
        ((continuous_const.mul hg).intervalIntegrable _ _) (fun r hr =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 2) (hg₀ r))
      _ = R^2*(∫ r in 0..R,g r) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (restore_cutoff_sliding_mass f hf h0 h1 d R hd) (sq_nonneg R)
  rw [←mul_assoc]
  norm_num only [Nat.cast_ofNat]
  change (3*(4*Real.pi/3)) * (∫ r in 0..R, r^2*g r) ≤ _
  exact (mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 3*(4*Real.pi/3))).trans_eq (by ring)

end ChaosF.S6
