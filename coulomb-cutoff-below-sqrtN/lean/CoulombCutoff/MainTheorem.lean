module

public import CoulombCutoff.Main
public import CoulombCutoff.Short.S4Average.Assembly
public import CoulombCutoff.Short.S2Log.Assembly

/-!
# Statement layer: the main theorems

States `shortMainStatement_holds : ShortMainStatement` (rev4 Theorem 1, A.S1.1), proved from the
fixed-time estimate (`fixed_time_of_averaging`, A.S4.23) by `main_of_fixedTime` (A.S2.16), and
`shortMainNonVacuity_holds`.  Both rest on the sorried infrastructure for now.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev4 Theorem 1 (`theo:main`; A.S1.1): `main_of_fixedTime` applied to
`fixed_time_of_averaging`. -/
theorem shortMainStatement_holds : ShortMainStatement :=
  main_of_fixedTime fixed_time_of_averaging

/-- Non-vacuity of Theorem 1 (A.I5.5, A.I1.1). -/
theorem shortMainNonVacuity_holds : ShortMainNonVacuity := by
  sorry

end CoulombCutoff
