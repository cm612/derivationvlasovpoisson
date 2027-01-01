module

public import VPFPChaos.Tracking.V2.V2Linear
public import VPFPChaos.Tracking.V2.V2Tag

/-!
# Block V2: change of measure (`eq:linear` and `eq:tag`)

This file assembles the two V2 targets: `trkV2Linear` (`eq:linear`, in `V2Linear.lean`)
and `trkV2Tag` (`eq:tag`, in `V2Tag.lean`).
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.V2

open VPFPChaos.Tracking.Interface

/-- The exported bundle of block V2: `eq:linear` and `eq:tag`. -/
theorem trkV2_all_proved : trkV2All :=
  ⟨trkV2_linear_proved, trkV2_tag_proved⟩

end VPFPChaos.Tracking.V2
