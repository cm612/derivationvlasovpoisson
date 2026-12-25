module

public import RieszChaos.ProofsB.Mid.MidChord
public import RieszChaos.ProofsB.Mid.MidN2Products

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped Interval InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Norm bound for the exact chord, at arbitrary shift size. This is
the nonnegative envelope used by both N4 single projections. -/
theorem mid_chord_norm_le (g : Pos→Pos) (hg : ContDiff ℝ 1 g) (v t : Pos) :
    ‖g (v+t)-g v‖≤‖t‖*(∫ l in (0:ℝ)..1,‖fderiv ℝ g (v+l•t)‖) := by
  rw [mid_velocity_chord g hg v t,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hc0 : Continuous (fun l : ℝ=>v+l•t) := continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous (fun l : ℝ=>fderiv ℝ g (v+l•t)) :=
    (hg.continuous_fderiv one_ne_zero).comp hc0
  have hC : Continuous (fun l : ℝ=>fderiv ℝ g (v+l•t) t) := hD.clm_apply continuous_const
  have hDi : IntegrableOn (fun l=>‖fderiv ℝ g (v+l•t)‖) (Icc (0:ℝ) 1) := hD.norm.continuousOn.integrableOn_Icc
  have hCi : IntegrableOn (fun l=>‖fderiv ℝ g (v+l•t) t‖) (Icc (0:ℝ) 1) := hC.norm.continuousOn.integrableOn_Icc
  have hDi' := hDi.mono_set Ioc_subset_Icc_self
  have hCi' := hCi.mono_set Ioc_subset_Icc_self
  refine (norm_integral_le_integral_norm _).trans ?_
  have H := integral_mono hCi' (hDi'.const_mul ‖t‖) (fun l=>(ContinuousLinearMap.le_opNorm _ _).trans_eq (mul_comm _ _))
  rw [integral_const_mul] at H
  exact H

/-- Integrate the chord parameter on the unit interval without loss in
the uniform second-row bound. -/
theorem mid_unit_chord_row {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (D : ℝ→Y→ℝ) (hD : Measurable (Function.uncurry D))
    {B R : ℝ} (hB : 0≤B) (hR : 0≤R) (hDb : ∀ l y,|D l y|≤B)
    (hDR : ∀ l,∫ y,D l y^2 ∂ν≤R^2) :
    ∫ y,(∫ l in (0:ℝ)..1,D l y)^2 ∂ν≤R^2 := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  haveI : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num⟩
  have H := mid_weighted_projection_l2 (μ:=μ) (ν:=ν) (fun _=>1) D measurable_const hD
      (B:=1) (C:=B) (L:=1) (R:=R) zero_le_one hB zero_le_one hR (fun _=>zero_le_one)
      (fun _=>le_rfl) hDb (by simp) hDR
  simp only [intervalIntegral.integral_of_le zero_le_one]
  simpa only [one_mul,μ] using H

end RieszChaos.ProofsB
