module

public import RieszChaos.ProofsB.SoftReverse.SdoDefs

/-! # Increment identity for the regularised two-point kernel (prefix `sdo_`) -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.M6

/-- `P^R_{s,t'} - P^R_{s,t} = (U_{t,s})^* P^R_{t,t'} U_{t,s}` (TeX 501-505, algebra of the propagator). -/
theorem sdo_increment {C' d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C' d T μ W) {s t t' : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T)
    (ht' : t' ∈ softTimeInterval T) :
    P_R O.U s t' - P_R O.U s t = (O.U t s)† ∘L (P_R O.U t t') ∘L (O.U t s) := by
  have hc : O.U t' s = O.U t' t ∘L O.U t s := (O.prop.composition t' ht' t ht s hs).symm
  unfold P_R
  rw [hc, ContinuousLinearMap.adjoint_comp]
  simp only [← ContinuousLinearMap.mul_def, mul_sub, sub_mul, one_mul, mul_assoc]
  abel

end RieszChaos.ProofsB
