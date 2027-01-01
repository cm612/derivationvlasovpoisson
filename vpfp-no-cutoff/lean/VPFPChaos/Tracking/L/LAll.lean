module

public import VPFPChaos.Tracking.L.LTimeZero
public import VPFPChaos.Tracking.M7.LowerClaim
public import VPFPChaos.Tracking.Interface.L

/-!
# Block L: unconditional assembly of `trkLAll`

This file discharges the time-zero continuity premise of
`VPFPChaos.Tracking.M7.trkM7_trackLowerClaim_of_continuity` with
`trkL_tz_timeZero_continuity`, and therefore proves the exact frozen target
`trkLAll` of block L.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Block L.** The unconditional lower bound and infinite order-`3/2`
moment of `eq:track`, i.e. the exact interface proposition `trkLAll`. -/
theorem trkL_all : Interface.trkLAll := by
  unfold Interface.trkLAll
  exact VPFPChaos.Tracking.M7.trkM7_trackLowerClaim_of_continuity
    (fun T C₀ m κ hT hm hκ ν fIn W E γ hdata =>
      trkL_tz_timeZero_continuity T C₀ m κ hT hm hκ ν hdata)

end VPFPChaos.Tracking
