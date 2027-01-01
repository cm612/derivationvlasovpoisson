module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S3.TVLsc
public import VPFPChaos.Tracking.S3.Mollification
public import VPFPChaos.Tracking.S3.Defect
public import VPFPChaos.Tracking.S3.Holder

/-!
# Block S3: assembly of the four conjuncts

This module combines the three conjuncts proved in the companion S3 modules with the
already integrated lower-semicontinuity result of `S3.TVLsc` to obtain the exact frozen
interface theorem `trkS3All`.

Main declaration: `trkS3All_proved`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open VPFPChaos.Tracking.Interface

/-- **Block S3**, proved: spatial mollification, `eq:defect`, the uniform `1/4`-Hölder
modulus in time, and lower semicontinuity of total variation. -/
theorem trkS3All_proved : trkS3All :=
  ⟨trkS3Mollification_proved, trkS3Defect_proved, trkS3Holder_proved, trkS3TVLsc_proved⟩

end VPFPChaos.Tracking.S3
