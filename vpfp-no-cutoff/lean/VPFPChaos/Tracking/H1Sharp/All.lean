module

public import VPFPChaos.Tracking.H1Sharp.LimitAllSharp

/-!
# H1Sharp: the sharp weighted energy inequality with time-dependent drift

The final statement `trkH1_sharp_time : trkH1SharpTime`, obtained from the mollification limit
`trkH1s_all_time` (which has the same statement, proved through the sharp static and mollified
energy inequalities).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H1Sharp

/-- **H1, sharp in `q`**: the weighted energy inequality with the sharp weight error. -/
theorem trkH1_sharp_time : trkH1SharpTime := trkH1s_all_time

end VPFPChaos.Tracking.H1Sharp
