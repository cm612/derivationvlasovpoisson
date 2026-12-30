module

public import RieszChaos.ProofsB.Mid.MidTranslatedDifference
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Exact first-order chord identity in velocity. No Taylor truncation
or expansion-smallness assumption is imposed on the shift. -/
theorem mid_clm_velocity_chord (g : Pos→(Pos→L[ℝ] ℝ)) (hg : ContDiff ℝ 1 g) (v t : Pos) :
    g (v+t)-g v=∫ l in (0:ℝ)..1,fderiv ℝ g (v+l•t) t := by
  have hder (l : ℝ) : HasDerivAt (fun l : ℝ=>g (v+l•t)) (fderiv ℝ g (v+l•t) t) l := by
    have hlin : HasDerivAt (fun l : ℝ=>v+l•t) t l := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id l).smul_const t).const_add v
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt l hlin
  have hc0 : Continuous (fun l : ℝ=>v+l•t) := continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous (fun l : ℝ=>fderiv ℝ g (v+l•t) t) :=
    ((hg.continuous_fderiv one_ne_zero).comp hc0).clm_apply continuous_const
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _=>hder l) (hc.intervalIntegrable (μ:=volume) 0 1)
  simpa [zero_smul,one_smul] using H.symm

/-- Norm bound for the exact chord, at arbitrary shift size. This is
the nonnegative envelope used by both N4 single projections. -/
theorem mid_clm_chord_norm_le (g : Pos→(Pos→L[ℝ] ℝ)) (hg : ContDiff ℝ 1 g) (v t : Pos) :
    ‖g (v+t)-g v‖≤‖t‖*(∫ l in (0:ℝ)..1,‖fderiv ℝ g (v+l•t)‖) := by
  rw [mid_clm_velocity_chord g hg v t,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hc0 : Continuous (fun l : ℝ=>v+l•t) := continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous (fun l : ℝ=>fderiv ℝ g (v+l•t)) :=
    (hg.continuous_fderiv one_ne_zero).comp hc0
  have hC : Continuous (fun l : ℝ=>fderiv ℝ g (v+l•t) t) := hD.clm_apply continuous_const
  have hDi : IntegrableOn (fun l=>‖fderiv ℝ g (v+l•t)‖) (Icc (0:ℝ) 1) := by
    have H : Continuous (fun l : ℝ=>‖fderiv ℝ g (v+l•t)‖) := (continuous_norm (E:=Pos→L[ℝ] (Pos→L[ℝ] ℝ))).comp hD
    exact H.continuousOn.integrableOn_Icc
  have hCi : IntegrableOn (fun l=>‖fderiv ℝ g (v+l•t) t‖) (Icc (0:ℝ) 1) := hC.norm.continuousOn.integrableOn_Icc
  have hDi' := hDi.mono_set Ioc_subset_Icc_self
  have hCi' := hCi.mono_set Ioc_subset_Icc_self
  refine (norm_integral_le_integral_norm _).trans ?_
  have H := integral_mono hCi' (hDi'.const_mul ‖t‖) (fun l=>(ContinuousLinearMap.le_opNorm _ _).trans_eq (mul_comm _ _))
  rw [integral_const_mul] at H
  exact H

/-- Uniform shifted row estimate: integrating the velocity chord in
its unit parameter costs no power. This supplies the j-row of the
difference in N4–N8, even for a large displacement relative to r/h. -/
theorem mid_clm_translated_difference_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (x v t : Pos)
    (hg : Measurable (Function.uncurry g))
    (hgd : ∀ j,ContDiff ℝ 1 (fun w=>g (x,w) j))
    (hm : Measurable (fun q : ℝ×Phase=>‖fderiv ℝ (fun w=>g (x,w) q.2) (v+q.1•t)‖))
    {B C M : ℝ} (hB : 0≤B) (hC : 0≤C) (hM : 0≤M)
    (hgb : ∀ z j,‖g z j‖≤B)
    (hdb : ∀ w j,‖fderiv ℝ (fun u=>g (x,u) j) w‖≤C)
    (hdr : ∀ w,∫ j,‖fderiv ℝ (fun u=>g (x,u) j) w‖^2 ∂μ≤M^2) :
    ∫ j,‖g (x,v+t) j-g (x,v) j‖^2 ∂μ ≤ ‖t‖^2*M^2 := by
  let D (l : ℝ) (j : Phase) := ‖fderiv ℝ (fun w=>g (x,w) j) (v+l•t)‖
  have hDm : Measurable (Function.uncurry D) := hm
  have hDb (l : ℝ) (j : Phase) : |D l j|≤C := by
    unfold D; rw [abs_of_nonneg (norm_nonneg (fderiv ℝ (fun w=>g (x,w) j) (v+l•t)))]; exact hdb _ _
  have H := mid_unit_chord_row (ν:=μ) D hDm hC hM hDb (fun l=>hdr _)
  have hbounded {f : Phase→ℝ} (hf : Measurable f) (K : ℝ) (hb : ∀ z,|f z|≤K) : Integrable f μ :=
    (integrable_const K).mono' hf.aestronglyMeasurable (ae_of_all _ fun z=>by simpa [Real.norm_eq_abs] using hb z)
  have hmeas : Measurable (fun j=>‖g (x,v+t) j-g (x,v) j‖) :=
    ((hg.comp (measurable_const.prodMk measurable_id)).sub (hg.comp (measurable_const.prodMk measurable_id))).norm
  have hI := hbounded (hmeas.pow_const 2) ((2*B)^2) (fun j=>by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hgb (x,v+t) j,hgb (x,v) j])) 2)
  have hQm : Measurable (fun j=>∫ l in (0:ℝ)..1,D l j) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (hDm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hQi := hbounded (hQm.pow_const 2) (C^2) (fun j=>by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [intervalIntegral.integral_of_le zero_le_one]
    let ν := volume.restrict (Set.Ioc (0:ℝ) 1)
    haveI : IsProbabilityMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num⟩
    have hDI : Integrable (fun l=>D l j) ν :=
      (integrable_const C).mono' (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun l=>by simpa [Real.norm_eq_abs] using hDb l j)
    exact abs_integral_le_integral_abs.trans ((integral_mono hDI.abs (integrable_const C) (fun l=>hDb l j)).trans_eq (by simp)))
  have hc (j : Phase) : ‖g (x,v+t) j-g (x,v) j‖≤‖t‖*(∫ l in (0:ℝ)..1,D l j) :=
    mid_clm_chord_norm_le _ (hgd j) v t
  have H' := integral_mono hI (hQi.const_mul (‖t‖^2)) (fun j=>by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hc j) 2
    exact hh.trans_eq (by ring))
  rw [integral_const_mul] at H'
  exact H'.trans (mul_le_mul_of_nonneg_left H (sq_nonneg _))

end RieszChaos.ProofsB
