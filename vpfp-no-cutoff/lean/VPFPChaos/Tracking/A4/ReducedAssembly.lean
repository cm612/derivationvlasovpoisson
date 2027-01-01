module

public import VPFPChaos.Tracking.A4.PreimageConst
public import VPFPChaos.Tracking.A4.FinalAssembly

/-!
# A4 assembly with the weighted spatial-density residual discharged

`PreimageConst.lean` proves `trkA4_WeightDensityLipschitz` unconditionally from the
uniform preimage-volume bound, without spatial `C¹` or exact phase-volume
preservation.  Combining it with `FinalAssembly.trkA4_all_of_inputs` leaves only the
second pointwise `U` branch and the weighted `L²` energy input as residual hypotheses
for the exact frozen `Interface.trkA4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The frozen `A4` interface from the second `U` branch and the weighted `L²` energy
input only; the weighted spatial-density input is proved unconditionally. -/
theorem trkA4_all_of_U2_energy_of_preimage
    (hU2 : trkA4_U2Branch) (hEn : trkA4_EnergyL2Input) : trkA4All :=
  trkA4_all_of_inputs trkA4_WeightDensityLipschitz_of_preimage_proved hU2 hEn

/-- The frozen `A4` interface from the second `U` branch and the TeX-shaped weighted
energy input only. -/
theorem trkA4_all_of_U2_tex_energy_of_preimage
    (hU2 : trkA4_U2Branch) (hEn : trkA4_EnergyL2InputTeX) : trkA4All :=
  trkA4_all_of_U2_energy_of_preimage hU2 (trkA4_EnergyL2Input_of_tex hEn)

end VPFPChaos.Tracking.A4
