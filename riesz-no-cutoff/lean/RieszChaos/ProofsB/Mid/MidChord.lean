module

public import RieszChaos.ProofsB.Mid.MidDoubleProjection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency false

/-- Exact first-order chord identity in velocity. No Taylor truncation
or expansion-smallness assumption is imposed on the shift. -/
theorem mid_velocity_chord (g : Pos→Pos) (hg : ContDiff ℝ 1 g) (v t : Pos) :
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

/-- Taking the inner product with the annular average preserves the
full chord formula and the exact 1/N factor. -/
theorem mid_velocity_chord_inner (g U : Pos→Pos) (hg : ContDiff ℝ 1 g)
    (v a : Pos) {N : ℕ} (hN : 0<N) :
    inner ℝ (U v) (g (v+(N:ℝ)⁻¹•a)-g v)=
      (N:ℝ)⁻¹*(∫ l in (0:ℝ)..1,inner ℝ (U v) (fderiv ℝ g (v+l•((N:ℝ)⁻¹•a)) a)) := by
  rw [mid_velocity_chord g hg v ((N:ℝ)⁻¹•a)]
  have hc0 : Continuous (fun l : ℝ=>v+l•((N:ℝ)⁻¹•a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous (fun l : ℝ=>fderiv ℝ g (v+l•((N:ℝ)⁻¹•a)) ((N:ℝ)⁻¹•a)) :=
    ((hg.continuous_fderiv one_ne_zero).comp hc0).clm_apply continuous_const
  have hI := (innerSL ℝ (U v)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ:=volume) 0 1)
  change (innerSL ℝ (U v)) (∫ l : ℝ in 0..1,fderiv ℝ g (v+l•((N:ℝ)⁻¹•a)) ((N:ℝ)⁻¹•a)) = _
  rw [←hI]
  simp only [innerSL_apply_apply, map_smul,smul_eq_mul,intervalIntegral.integral_const_mul]

end RieszChaos.ProofsB
