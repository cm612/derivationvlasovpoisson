module

public import RieszChaos.ProofsB.CutAssemblyM6.Adapter
public import RieszChaos.ProofsB.CutM1.Measurability
public import RieszChaos.ProofsB.CutM1.M3Final

/-!
# Wiring check against the rebuilt `CutM1` package

Checks that the three theorem types exported by the rebuilt `CutM1` package
are definitionally the frozen `m1`/`m3` field shapes of `Adapter`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RieszChaos.ProofsB.CutAssemblyM6

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.CutAssemblyM6

theorem m6_wiring_m1_good_meas (D : CutTrial) : M6M1GoodMeas D :=
  RieszChaos.ProofsB.CutM1.m1_good_meas_of_trial D

theorem m6_wiring_m3_integrable_LT (D : CutTrial) : M6M3IntegrableLT D :=
  RieszChaos.ProofsB.CutM1.m1_m3_integrable_LT_trial D

theorem m6_wiring_m3_intervalIntegrable_LT (D : CutTrial) :
    M6M3IntervalIntegrableLT D :=
  RieszChaos.ProofsB.CutM1.m1_m3_intervalIntegrable_LT_trial D

end RieszChaos.ProofsB.CutAssemblyM6
