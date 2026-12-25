module
public import RepulsiveChaos.Fast.Metric.GapCurve
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

theorem metric_ennreal_half_sq (x : ℝ≥0∞) : (x^(1/2:ℝ))^2 = x := by
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

theorem ac_sq_increment {g : ℝ → ℝ} {T C : ℝ} (hC : 0 ≤ C)
    (hg : AbsolutelyContinuousOnInterval g 0 T) (E : ℝ → ℝ)
    (hE : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), |deriv g t|^2 ≤ C*E t) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      ENNReal.ofReal |g b-g a|^2 ≤ ENNReal.ofReal (C*(b-a))*
        ∫⁻ t in Icc a b, ENNReal.ofReal (E t) := by
  intro a b ha hab hb
  have hT : 0 ≤ T := ha.trans (hab.trans hb)
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hAC : AbsolutelyContinuousOnInterval g a b :=
    hg.mono (by rw [uIcc_of_le hab,uIcc_of_le hT]; exact hsub)
  have hi : IntegrableOn (deriv g) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hAC.intervalIntegrable_deriv
  have hFTC : (∫ t in Icc a b, deriv g t)=g b-g a := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
    exact hAC.integral_deriv_eq_sub
  let μ := volume.restrict (Icc a b)
  let f (t : ℝ) := ENNReal.ofReal |deriv g t|
  have hf : AEMeasurable f μ := by simpa [f,Real.norm_eq_abs] using hi.norm.aemeasurable.ennreal_ofReal
  have hnorm : ENNReal.ofReal |g b-g a| ≤ ∫⁻ t, f t ∂μ := by
    rw [← hFTC]
    have h := norm_integral_le_integral_norm (f:=deriv g) (μ:=μ)
    simp only [Real.norm_eq_abs] at h
    have he := ENNReal.ofReal_le_ofReal h
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [Real.norm_eq_abs] using hi.norm)
      (Filter.Eventually.of_forall (fun t => abs_nonneg (deriv g t)))] at he
    exact he
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
      (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1:ℝ≥0∞)) μ)
  have hholder' : (∫⁻ t, f t ∂μ) ≤ (∫⁻ t, f t^2 ∂μ)^(1/2:ℝ)*(μ univ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,ENNReal.rpow_two,one_pow,one_mul] using hholder
  have hh : (ENNReal.ofReal |g b-g a|)^2 ≤ (∫⁻ t, f t^2 ∂μ)*μ univ := by
    have h := ENNReal.pow_le_pow_left (n:=2) (hnorm.trans hholder')
    rwa [mul_pow,metric_ennreal_half_sq,metric_ennreal_half_sq] at h
  have hE' : ∀ᵐ t ∂μ, |deriv g t|^2 ≤ C*E t :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hE
  have hbound : (∫⁻ t, f t^2 ∂μ) ≤ ENNReal.ofReal C*(∫⁻ t, ENNReal.ofReal (E t) ∂μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hE'] with t ht
    unfold f
    rw [← ENNReal.ofReal_pow (abs_nonneg _) 2,← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal ht
  refine hh.trans ((mul_le_mul_left hbound _).trans_eq ?_)
  unfold μ
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,ENNReal.ofReal_mul hC]
  ac_rfl

end RepulsiveChaos
