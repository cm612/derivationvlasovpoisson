module
public import RieszChaos.ProofsB.Mid.MidRieszVector
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
/-- Exact centering of vector gradient follows from covector
centering by the Riesz linear isometry. -/
theorem mid_riesz_center {μ : Measure Phase} [IsProbabilityMeasure μ]
    (D : Phase→(Pos→L[ℝ] ℝ)) (hm : Measurable D) {B : ℝ}
    (hb : ∀ j,‖D j‖≤B) (hc : ∫ j,D j ∂μ=0) :
    ∫ j,midRieszCLM (D j) ∂μ=0 := by
  have hI : Integrable D μ := (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [midRieszCLM.integral_comp_comm hI,hc,map_zero]
end RieszChaos.ProofsB
