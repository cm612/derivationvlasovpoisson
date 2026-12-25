module
public import RieszChaos.ProofsB.Mid.MidN7Assembly
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- The eight raw projections in N7 in exact physical label order.
This is pure coordinate bookkeeping, without integration hypotheses. -/
theorem mid_quad_projection_shapes {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (V : X→X→X→X→ℝ) (z : Fin 4→X) :
    let K (z : Fin 4→X) := V (z 0) (z 1) (z 2) (z 3)
    midRaw μ ∅ K [0,1,2] z = V (z 0) (z 1) (z 2) (z 3) ∧
    midRaw μ {0} K [0,1,2] z = (∫ i,V i (z 1) (z 2) (z 3) ∂μ) ∧
    midRaw μ {1} K [0,1,2] z = (∫ j,V (z 0) j (z 2) (z 3) ∂μ) ∧
    midRaw μ {2} K [0,1,2] z = (∫ k,V (z 0) (z 1) k (z 3) ∂μ) ∧
    midRaw μ {0,1} K [0,1,2] z = (∫ i,∫ j,V i j (z 2) (z 3) ∂μ ∂μ) ∧
    midRaw μ {0,2} K [0,1,2] z = (∫ i,∫ k,V i (z 1) k (z 3) ∂μ ∂μ) ∧
    midRaw μ {1,2} K [0,1,2] z = (∫ j,∫ k,V (z 0) j k (z 3) ∂μ ∂μ) ∧
    midRaw μ {0,1,2} K [0,1,2] z = (∫ i,∫ j,∫ k,V i j k (z 3) ∂μ ∂μ ∂μ) := by
  intro K
  have h01 : (0:Fin 4)≠1 := by decide
  have h02 : (0:Fin 4)≠2 := by decide
  have h03 : (0:Fin 4)≠3 := by decide
  have h12 : (1:Fin 4)≠2 := by decide
  have h13 : (1:Fin 4)≠3 := by decide
  have h23 : (2:Fin 4)≠3 := by decide
  simp [midRaw,midP,K,h01,h02,h03,h12,h13,h23,Ne.symm h01,Ne.symm h02,Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23]
end RieszChaos.ProofsB
