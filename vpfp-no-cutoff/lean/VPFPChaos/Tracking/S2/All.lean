module

public import VPFPChaos.Tracking.S2.SmoothContinuity
public import VPFPChaos.Tracking.S2.VolumePreserve

/-!
# Block S2: the fixed-noise reference flow and spatial densities

Assembly of derivative continuity, phase-volume preservation, the derivative bound and
both spatial-density targets into the exact frozen `trkS2All` proposition.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface

/-- The fixed-noise reference flow is `C¹`, volume preserving and satisfies the velocity
derivative bound. -/
theorem trkS2Flow_proved : trkS2Flow := by
  intro T C₀ m κ hT _hm _hκ
  refine ⟨Real.exp ((1 + max C₀ 0) * T), Real.exp_pos _, ?_⟩
  intro ν hν0 _hν1 E hE_bdd hE_lip hE_cd hE_meas
  let hE : trkS2_FieldData T C₀ E :=
    ⟨hE_bdd, hE_lip, fun r hr => (hE_cd r hr).continuous, hE_meas⟩
  refine ⟨trkS2_flowMap hE hT.le hν0, ?_, ?_, ?_, ?_⟩
  · exact trkS2_flowMap_flowEq hE hT.le hν0
  · intro p s t hs hst htT
    exact trkS2_flowMap_contDiff hE hE_cd hT.le hν0 p hs hst htT
  · intro p s t hs hst htT
    exact trkS2_flowMap_volumePreserving_of_contDiff hT.le hν0 hE hE_cd p hs hst htT
  · intro p s t hs hst htT z
    exact trkS2_deriv_bound_of_flowEq (hE_lip := hE_lip)
      (trkS2_flowMap_flowEq hE hT.le hν0) p s t hs hst htT z

/-- **Block S2.** The reference flow and both spatial-image density and mass bounds. -/
theorem trkS2_all : trkS2All :=
  ⟨trkS2Flow_proved, trkS2WeightAndFInDensity_proved⟩

end VPFPChaos.Tracking.S2
