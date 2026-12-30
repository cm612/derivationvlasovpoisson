module

public import RieszChaos.ProofsB.Mid.MidChord
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- Variable-coefficient integration by parts for a projection of a
velocity derivative; unlike the force-only version the coefficient
itself depends on velocity. The three hypotheses are the usual
absolute integrability of the product and two differentiated products. -/
theorem mid_variable_projection_ibp (p f U : Phase→ℝ) (e : Pos)
    (hp : Differentiable ℝ p) (hf : Differentiable ℝ f) (hU : Differentiable ℝ U)
    (h1 : Integrable (fun z=>f z*U z*fderiv ℝ p z (0,e)) volume)
    (h2 : Integrable (fun z=>p z*(fderiv ℝ f z (0,e)*U z+f z*fderiv ℝ U z (0,e))) volume)
    (h3 : Integrable (fun z=>f z*U z*p z) volume) :
    (∫ z,f z*U z*fderiv ℝ p z (0,e)) =
      -(∫ z,p z*(fderiv ℝ f z (0,e)*U z+f z*fderiv ℝ U z (0,e))) := by
  let φ := fun z=>f z*U z
  have hφ : Differentiable ℝ φ := hf.mul hU
  have hder (z : Phase) : fderiv ℝ φ z (0,e)=
      fderiv ℝ f z (0,e)*U z+f z*fderiv ℝ U z (0,e) := by
    change fderiv ℝ (f*U) z (0,e)=_
    rw [(hf z).hasFDerivAt.mul (hU z).hasFDerivAt |>.fderiv]
    simp [mul_comm,add_comm]
  letI : (volume : Measure Phase).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod Pos Pos]
    infer_instance
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=(volume : Measure Phase)) (f:=φ) (g:=p) (v:=(0,e))
    (by simpa only [hder,mul_comm] using h2) h1 h3 (fun z _=>hφ z) (fun z _=>hp z)
  simpa only [hder,φ,mul_comm] using H

end RieszChaos.ProofsB
