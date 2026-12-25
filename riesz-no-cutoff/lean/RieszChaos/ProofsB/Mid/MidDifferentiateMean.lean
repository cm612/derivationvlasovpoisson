module

public import RieszChaos.ProofsB.Mid.MidRawDerivativeMeas
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Differentiate a finite-law vector centering with its actual
fderiv, given a uniform fixed-scale derivative bound. The derivative
inside the integral is not an assumed centering approximation. -/
theorem mid_differentiate_mean {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (F : Pos→X→Pos) {B D : ℝ}
    (hFm : ∀ v,Measurable (F v)) (hFb : ∀ v z,‖F v z‖≤B)
    (hD : ∀ v z,DifferentiableAt ℝ (fun w=>F w z) v)
    (hDm : ∀ v,Measurable (fun z=>fderiv ℝ (fun w=>F w z) v))
    (hDb : ∀ v z,‖fderiv ℝ (fun w=>F w z) v‖≤D)
    (v : Pos) :
    HasFDerivAt (fun w=>∫ z,F w z ∂μ) (∫ z,fderiv ℝ (fun w=>F w z) v ∂μ) v := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=F) (F':=fun v z=>fderiv ℝ (fun w=>F w z) v) (s:=univ) (bound:=fun _=>D) (μ:=μ)
    univ_mem (Eventually.of_forall fun v=>(hFm v).aestronglyMeasurable) ?_
    (hDm v).aestronglyMeasurable (ae_of_all _ fun z v _=>hDb v z)
    (integrable_const _) (ae_of_all _ fun z v _=>(hD v z).hasFDerivAt)
  exact (integrable_const B).mono' (hFm v).aestronglyMeasurable (ae_of_all _ (hFb v))

/-- Exact derivative of a first-mark centered kernel and its
integrability: the mean derivative is taken with respect to the
same original law, not a shifted reference. -/
theorem mid_centered_fderiv {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (F : Pos→X→Pos) {B D : ℝ}
    (hFm : ∀ v,Measurable (F v)) (hFb : ∀ v z,‖F v z‖≤B)
    (hD : ∀ v z,DifferentiableAt ℝ (fun w=>F w z) v)
    (hDm : ∀ v,Measurable (fun z=>fderiv ℝ (fun w=>F w z) v))
    (hDb : ∀ v z,‖fderiv ℝ (fun w=>F w z) v‖≤D)
    (v : Pos) (z : X) :
    HasFDerivAt (fun w=>F w z-∫ y,F w y ∂μ)
      (fderiv ℝ (fun w=>F w z) v-∫ y,fderiv ℝ (fun w=>F w y) v ∂μ) v := by
  exact (hD v z).hasFDerivAt.sub (mid_differentiate_mean F hFm hFb hD hDm hDb v)

end RieszChaos.ProofsB
