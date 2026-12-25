module

public import ChaosF.Section3.Proofs.WkAssemble
public import ChaosF.Section3.Proofs.WkKernel

/-! # Part F: the uniform bounds for the fixed set (prefix `wk_`) -/

@[expose] public section

namespace ChaosF.Proofs

/-- `Work.fixed_bounds_unif`. -/
theorem fixed_unif : ChaosF.Work.FixedUnif :=
  wk_fixed_of_kernel (fun h f g => wk_kernel h f g)

end ChaosF.Proofs
