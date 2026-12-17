module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Long.S1Intro.Vacuum
public import CoulombCutoff.Long.S4Pair.Assembly
public import CoulombCutoff.Long.S5Paths.ProofPaths
public import CoulombCutoff.Long.S6Visits.Assembly
public import CoulombCutoff.Long.S7Fluct.Convergence

/-!
# The headline theorems of rev3 (Stage B)

The top module of Stage B: the theorems `long_main_holds` (Theorem 1), `visits_holds` (Theorem 3),
`fluct_holds` (Theorem 4), `log_correction_holds` (Proposition 5) and `paths_holds`
(Proposition 6) of the long paper rev3, each obtained from its assembly. The statements are
`Prop`s defined in the statement layer, which imports none of the proofs:
* `LongMainStatement` (`Long/Statement.lean`, B.1.1);
* `VisitsStatement` (`Long/S1Intro/Visits.lean`, B.1.4);
* `FluctStatement` (`Long/S1Intro/Fluct.lean`, B.1.5);
* `LogCorrectionStatement` (`Long/S2Law/PropLog.lean`, B.2.1);
* `PathsStatement` (`Long/S2Law/PropPaths.lean`, B.2.2).
The assemblies are `long_main_of_pieces` (`Long/S1Intro/Vacuum.lean`, §2.3 and B.1.8),
`visits_of_pieces` (`Long/S6Visits/Assembly.lean`, §6.1), `fluct_of_pieces`
(`Long/S7Fluct/Convergence.lean`, §7), `log_correction_of_pieces` (`Long/S4Pair/Assembly.lean`,
§§3-4) and `paths_of_section5` (`Long/S5Paths/ProofPaths.lean`, §5). No `sorry` is written here:
the remaining ones are at the pieces.

Main declarations: `log_correction_holds`, `paths_holds`, `long_main_holds`, `visits_holds`,
`fluct_holds`.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev3 Proposition 5 (`prop:log`, L668-681; B.2.1), from §§3-4. -/
theorem log_correction_holds : LogCorrectionStatement :=
  log_correction_of_pieces

/-- rev3 Proposition 6 (`prop:paths`, L691-696; B.2.2), from §5. -/
theorem paths_holds : PathsStatement :=
  paths_of_section5

/-- rev3 Theorem 1 (`theo:main`, L184-217; B.1.1), from Propositions 5 and 6 (§2.3, B.1.8). -/
theorem long_main_holds : LongMainStatement :=
  long_main_of_pieces log_correction_holds paths_holds

/-- rev3 Theorem 3 (`theo:visits`, L267-279; B.1.4), from Theorem 1 (§6.1). -/
theorem visits_holds : VisitsStatement :=
  visits_of_pieces long_main_holds

/-- rev3 Theorem 4 (`theo:fluct`, L304-327; B.1.5), from §7. -/
theorem fluct_holds : FluctStatement :=
  fluct_of_pieces

end CoulombCutoff
