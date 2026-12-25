module
public import RieszChaos.ProofsB.Mid.MidScalarSecondChord
public import RieszChaos.ProofsB.Mid.MidChordLIntegral
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Norm of the exact second-order scalar remainder. The Hessian is
integrated along the true chord, so no comparison with r/h is needed. -/
theorem mid_scalar_second_chord_bound (g : Pos→ℝ) (hg : ContDiff ℝ 2 g) (v t : Pos) :
    ‖g (v+t)-g v-fderiv ℝ g v t‖ ≤ ‖t‖^2*(∫ l in (0:ℝ)..1,‖fderiv ℝ (fderiv ℝ g) (v+l•t)‖) := by
  rw [mid_scalar_second_chord g hg v t,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m:=1) (by norm_num)
  have hc0 : Continuous (fun l : ℝ=>v+l•t) := continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous (fun l : ℝ=>fderiv ℝ (fderiv ℝ g) (v+l•t)) := (hg'.continuous_fderiv one_ne_zero).comp hc0
  have hEq (l : ℝ) : fderiv ℝ (fun z=>fderiv ℝ g z t) (v+l•t) t =
      fderiv ℝ (fderiv ℝ g) (v+l•t) t t := by
    rw [fderiv_clm_apply (hg'.differentiable one_ne_zero _ ) (differentiableAt_const t)]
    simp [ContinuousLinearMap.flip_apply]
  simp_rw [hEq]
  have hC : Continuous (fun l : ℝ=>(1-l) • fderiv ℝ (fderiv ℝ g) (v+l•t) t t) :=
    (continuous_const.sub continuous_id').smul ((hD.clm_apply continuous_const).clm_apply continuous_const)
  have hD' : Continuous (fun l : ℝ=>‖fderiv ℝ (fderiv ℝ g) (v+l•t)‖) :=
    (continuous_norm (E:=Pos→L[ℝ] (Pos→L[ℝ] ℝ))).comp hD
  have hDI := (hD'.continuousOn.integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=1)).mono_set Ioc_subset_Icc_self
  have hCI := (hC.norm.continuousOn.integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=1)).mono_set Ioc_subset_Icc_self
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply setIntegral_mono_on hCI (hDI.const_mul _) measurableSet_Ioc
  intro l hl
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl.2)]
  have hpoint := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ g) (v+l•t) t) t).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ g) (v+l•t)) t) (norm_nonneg t))
  refine (mul_le_mul_of_nonneg_left hpoint (sub_nonneg.mpr hl.2)).trans ?_
  have h1 : 1-l≤1 := by linarith [hl.1]
  exact (mul_le_of_le_one_left (by positivity : 0≤‖fderiv ℝ (fderiv ℝ g) (v+l•t)‖*‖t‖*‖t‖) h1).trans_eq (by ring)
end RieszChaos.ProofsB
