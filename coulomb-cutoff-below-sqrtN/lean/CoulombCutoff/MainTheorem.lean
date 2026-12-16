module

public import CoulombCutoff.Main

/-!
# Statement layer: the main theorems

States `shortMainStatement_holds : ShortMainStatement` (rev4 Theorem 1, A.S1.1) and
`shortMainNonVacuity_holds`.  Both are proved from the library at the end of the formalisation;
for now they are `sorry`.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev4 Theorem 1 (`theo:main`; A.S1.1). -/
theorem shortMainStatement_holds : ShortMainStatement := by
  sorry

/-- Non-vacuity of Theorem 1 (A.I5.5, A.I1.1). -/
theorem shortMainNonVacuity_holds : ShortMainNonVacuity := by
  sorry

end CoulombCutoff
