module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Integration by parts converts nested time integrals to a single
weighted dwell integral. No order or sign assumptions on the integrand. -/
theorem nested_time_integral (g : ℝ → ℝ) (hg : Continuous g) (a t : ℝ) :
    (∫ v in a..t, ∫ w in a..v, g w) = ∫ w in a..t, (t-w)*g w := by
  let G : ℝ → ℝ := fun v => ∫ w in a..v, g w
  have hd (v : ℝ) : HasDerivAt G (g v) v :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a v)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hu : Continuous (fun w : ℝ => t-w) := continuous_const.sub continuous_id
  have hu' (w : ℝ) : HasDerivAt (fun w : ℝ => t-w) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu.continuousOn hc.continuousOn (fun w _ => hu' w) (fun w _ => hd w)
    (continuous_const.intervalIntegrable a t) (hg.intervalIntegrable a t)
  change (∫ w in a..t, (t-w)*g w) = (t-t)*G t-(t-a)*G a-∫ w in a..t, -1*G w at h
  have hGa : G a=0 := intervalIntegral.integral_same
  rw [hGa,sub_self,zero_mul,mul_zero,sub_zero] at h
  have hn : (∫ w in a..t, -1*G w) = -(∫ w in a..t,G w) := by
    simp only [neg_mul,one_mul,intervalIntegral.integral_neg]
  rw [hn,zero_sub,neg_neg] at h
  exact h.symm

/-- Weighted dwell. The reciprocal-square and reciprocal-linear integrals
are the only inputs from the dyadic shell analysis. -/
theorem double_dwell_of_single (a t u A q r J : ℝ) (hat : a ≤ t)
    (hu : 0 < u) (hA : 0 ≤ A) (hq : 0 ≤ q) (hr : 0 < r) (hJ : 0 ≤ J)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hpos : ∀ w, 0 < ρ w)
    (hmin : r ≤ ρ t) (hgap : ∀ w ∈ Icc a t, t-w ≤ A*(ρ t+ρ w)/u)
    (h2 : (∫ w in Icc a t,q/(ρ w)^2) ≤ 8*A*q/(r*u))
    (h1 : (∫ w in Icc a t,q/ρ w) ≤ 4*A*q*J/u) :
    (∫ v in Icc a t, ∫ w in Icc a v,q/(ρ w)^2) ≤
      (8+4*J)*A^2*q*ρ t/(r*u^2) := by
  let g : ℝ → ℝ := fun w => q/(ρ w)^2
  let f : ℝ → ℝ := fun w => q/ρ w
  have hg : Continuous g := continuous_const.div (hc.pow 2) fun w => pow_ne_zero _ (hpos w).ne'
  have hf : Continuous f := continuous_const.div hc fun w => (hpos w).ne'
  have he : (∫ v in Icc a t, ∫ w in Icc a v,g w) = ∫ v in a..t, ∫ w in a..v,g w := by
    rw [intervalIntegral.integral_of_le hat, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    change (∫ w in Icc a v,g w) = ∫ w in a..v,g w
    rw [intervalIntegral.integral_of_le hv.1, integral_Icc_eq_integral_Ioc]
  change (∫ v in Icc a t, ∫ w in Icc a v,g w) ≤ _
  rw [he,nested_time_integral g hg,intervalIntegral.integral_of_le hat,← integral_Icc_eq_integral_Ioc]
  have hle : ∀ w ∈ Icc a t, (t-w)*g w ≤ (A/u)*(ρ t*g w+f w) := by
    intro w hw
    have hnon : 0 ≤ g w := div_nonneg hq (sq_nonneg _)
    calc
      _ ≤ (A*(ρ t+ρ w)/u)*g w := mul_le_mul_of_nonneg_right (hgap w hw) hnon
      _ = _ := by dsimp [g,f]; field_simp [hu.ne',(hpos w).ne']
  have hcg : Continuous (fun w => (t-w)*g w) := (continuous_const.sub continuous_id).mul hg
  have hcf : Continuous (fun w => (A/u)*(ρ t*g w+f w)) :=
    continuous_const.mul ((continuous_const.mul hg).add hf)
  calc
    _ ≤ ∫ w in Icc a t,(A/u)*(ρ t*g w+f w) :=
      setIntegral_mono_on (hcg.continuousOn.integrableOn_compact isCompact_Icc)
        (hcf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hle
    _ = (A/u)*(ρ t*(∫ w in Icc a t,g w)+∫ w in Icc a t,f w) := by
      rw [integral_const_mul,integral_add ((hg.continuousOn.integrableOn_compact isCompact_Icc).const_mul (ρ t))
        (hf.continuousOn.integrableOn_compact isCompact_Icc),integral_const_mul]
    _ ≤ (A/u)*(ρ t*(8*A*q/(r*u))+4*A*q*J/u) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (hpos t).le) h1) (div_nonneg hA hu.le)
    _ ≤ _ := by
      field_simp [hu.ne',hr.ne']
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) (mul_nonneg hq hJ)) (sub_nonneg.mpr hmin)]

end RepulsiveChaos.StepRest
