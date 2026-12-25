module
public import RieszChaos.ProofsB.Mid.MidDominatedProjection
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
/-- Integrating an additional independent probability coordinate
retains the uniform second norm. -/
theorem mid_uniform_integral_l2 {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (V : X→Y→ℝ) (hVm : Measurable (Function.uncurry V))
    {B R : ℝ} (hB : 0≤B) (hR : 0≤R)
    (hVb : ∀ x y,|V x y|≤B) (hVr : ∀ x,∫ y,V x y^2 ∂ν≤R^2) :
    (∫ y,(∫ x,V x y ∂μ)^2 ∂ν)≤R^2 := by
  have hDm : Measurable (Function.uncurry (fun x y=>|V x y|)) := by change Measurable (fun q : X×Y=>|V q.1 q.2|); simpa only [Real.norm_eq_abs,Function.uncurry] using hVm.norm
  have H := mid_dominated_projection_l2 (μ:=μ) (ν:=ν) (fun _=>1) (fun x y=>|V x y|) V measurable_const hDm hVm
    zero_le_one hB zero_le_one hR (fun _=>zero_le_one) (fun _=>le_rfl) (fun _ _=>abs_nonneg _) hVb
    (fun x y=>by rw [one_mul]) (by simp) (fun x=>by simpa only [sq_abs] using hVr x)
  simpa using H
end RieszChaos.ProofsB
