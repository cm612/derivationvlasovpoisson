module

public import RieszChaos.ProofsB.Mid.MidPrimitiveDerivativeCenter
public import RieszChaos.ProofsB.Mid.MidProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

/-- Centered scalar derivative evaluated at an arbitrary coefficient
independent of the integrated label; no bound on the coefficient
is needed beyond fixed-value continuity of evaluation. -/
theorem mid_linear_center_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : X→(Pos→L[ℝ] ℝ)) (hD : Integrable D μ) (h0 : (∫ z,D z ∂μ)=0)
    (v : Pos) : (∫ z,D z v ∂μ)=0 := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have H := L.integral_comp_comm hD
  change (∫ z,D z v ∂μ)=(∫ z,D z ∂μ) v at H
  rw [h0] at H
  simpa using H

/-- Apply a fixed scalar derivative to a centered vector row. -/
theorem mid_centered_vector_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : X→Pos) (hF : Integrable F μ) (h0 : (∫ z,F z ∂μ)=0)
    (D : Pos→L[ℝ] ℝ) : (∫ z,D (F z) ∂μ)=0 := by
  have H := D.integral_comp_comm hF
  change (∫ z,D (F z) ∂μ)=D (∫ z,F z ∂μ) at H
  rw [h0,map_zero] at H
  exact H

end RieszChaos.ProofsB
