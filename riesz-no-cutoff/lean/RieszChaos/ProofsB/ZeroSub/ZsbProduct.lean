module

public import RieszChaos.Proofs.RegKernelPhys

/-! # Product scalar continuity for the phase pair -/
@[expose] public section

namespace RieszChaos.ProofsB

theorem zsb_pair_smul : ContinuousSMul ℝ (Phase × Phase) := inferInstance

#print axioms zsb_pair_smul

end RieszChaos.ProofsB
