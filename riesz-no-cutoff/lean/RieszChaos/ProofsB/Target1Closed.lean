module

public import RieszChaos.ProofsB.FlatCentring
public import RieszChaos.ProofsB.FlatTCont
public import RieszChaos.ProofsB.FlatPulledBackOperator

@[expose] public section

open MeasureTheory Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Complete drop-in proof of the frozen target `exists_linearisedData_zero`
from the verified m1/m2/m3/m4 components. -/
theorem m3_target1_closed {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) : Nonempty (LinearisedData α T f) := by
  have hα : IsRieszExponent α :=
    RieszChaos.isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨D⟩ := RieszChaos.FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨Tfam, hrep⟩ :=
    RieszChaos.ProofsB.m2_exists_pulledBackOperator_of_frameData hf hα D
  have hcont : ContinuousOn Tfam (profileTimeInterval T) := by
    intro t0 ht0
    exact RieszChaos.FlatM4.flat_pulledBackOp_tendsto_norm hf hα D hrep ht0
  exact flat_linearisedData_nonempty_of_operator_noSchur hf hα1 hαmax
    D.frame Tfam hrep hcont

#print axioms RieszChaos.ProofsB.m3_target1_closed

end RieszChaos.ProofsB
