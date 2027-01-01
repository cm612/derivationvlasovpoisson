module

public import VPFPChaos.Tracking.A4.A4EnergyReduction
public import VPFPChaos.Tracking.A4.ReducedAssembly
public import VPFPChaos.Tracking.A4.EnergyMeasurable

/-!
# A4 assembly from the two remaining residuals

The frozen `Interface.trkA4All` was already reduced in production to the second
pointwise branch `trkA4_U2Branch` and the scalar energy input `trkA4_EnergyL2Input`
(`trkA4_all_of_U2_energy_of_preimage`).  `A4EnergyReduction.lean` proves that the
integrated weak-backward energy inequality `trkA4_WeakBackwardEnergyInequality`
implies the scalar `trkA4_EnergyL2Bound`, and `EnergyMeasurable.lean` converts that
bound to `trkA4_EnergyL2Input`.  This file records the resulting exact conditional
assembly of the frozen `trkA4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The frozen `trkA4All` from the second `U` branch and the weak-backward energy
inequality only. -/
theorem trkA4_all_of_U2_weakBackwardEnergy
    (hU2 : trkA4_U2Branch) (hWeak : trkA4_WeakBackwardEnergyInequality) : trkA4All :=
  trkA4_all_of_U2_energy_of_preimage hU2
    (trkA4_energyL2Input_of_bound (trkA4_energyL2Bound_of_weakBackwardEnergy hWeak))

/-- The frozen `trkA4All` from the second `U` branch and the weak-backward energy
inequality, routed through the TeX-shaped bound. -/
theorem trkA4_all_of_U2_weakBackwardEnergy_tex
    (hU2 : trkA4_U2Branch) (hWeak : trkA4_WeakBackwardEnergyInequality) : trkA4All :=
  trkA4_all_of_U2_tex_energy_of_preimage hU2
    (trkA4_energyL2TeX_of_bound (trkA4_energyL2TeXBound_of_weakBackwardEnergy hWeak))

end VPFPChaos.Tracking.A4
