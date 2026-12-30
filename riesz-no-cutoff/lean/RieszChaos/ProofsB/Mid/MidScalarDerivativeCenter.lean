module

public import RieszChaos.ProofsB.Mid.MidDifferentiateMean

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
set_option backward.isDefEq.respectTransparency false

/-- Exact centering of the velocity derivative of a scalar centered
kernel. A uniform fixed-cutoff derivative bound is used only for
interchanging derivative and integration. -/
theorem mid_scalar_derivative_center {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (F : Pos→X→ℝ) {B D : ℝ}
    (hFm : ∀ v,Measurable (F v)) (hFb : ∀ v z,‖F v z‖≤B)
    (hD : ∀ v z,DifferentiableAt ℝ (fun w=>F w z) v)
    (hDm : ∀ v,Measurable (fun z=>fderiv ℝ (fun w=>F w z) v))
    (hDb : ∀ v z,‖fderiv ℝ (fun w=>F w z) v‖≤D)
    (hcenter : ∀ v,∫ z,F v z ∂μ=0) (v : Pos) :
    (∫ z,fderiv ℝ (fun w=>F w z) v ∂μ)=0 := by
  have H : HasFDerivAt (fun w=>∫ z,F w z ∂μ) (∫ z,fderiv ℝ (fun w=>F w z) v ∂μ) v := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=F) (F':=fun v z=>fderiv ℝ (fun w=>F w z) v) (s:=univ) (bound:=fun _=>D) (μ:=μ)
      univ_mem (Eventually.of_forall fun v=>(hFm v).aestronglyMeasurable) ?_
      (hDm v).aestronglyMeasurable (ae_of_all _ fun z v _=>hDb v z)
      (integrable_const _) (ae_of_all _ fun z v _=>(hD v z).hasFDerivAt)
    exact (integrable_const B).mono' (hFm v).aestronglyMeasurable (ae_of_all _ (hFb v))
  rw [show (fun w=>∫ z,F w z ∂μ)=(fun _ : Pos=>0) from funext hcenter] at H
  simpa using H.fderiv.symm

end RieszChaos.ProofsB
