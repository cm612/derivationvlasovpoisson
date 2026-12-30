module

public import RieszChaos.ProofsB.SoftReverse.Sdwf3Fwd
public import RieszChaos.ProofsB.SoftReverse.Sdpg3Main
public import RieszChaos.ProofsB.SoftReverse.Sdwr1Remainder
public import RieszChaos.ProofsB.SoftReverse.Sdwr2Fourth
public import RieszChaos.ProofsB.SoftReverse.Sdwr3Mean

/-! # The forward input `SdvFwdStmt` of the soft theorem from the `L²` sup bound (prefix `sdwf_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

/-- **`sdwf_forward`.** The forward input from `SdvSupStmt` alone. -/
theorem sdwf_forward (hSup : SdvSupStmt) : SdvFwdStmt :=
  sdwf_fwd_of sdpg_comparison (sdwr_remainder hSup) sdwr_fourth sdwr_mean_cont

end RieszChaos.ProofsB
