# Lean formalisation of Part A

This package covers **Part A** of the [repository roadmap](../../README.md): the Coulomb
and gravitational mean-field limit below the square-root cutoff, in the short
([rev4](../Coulomb-cutoff-rev4.tex)) and long ([rev3](../Coulomb-cutoff-rev3.tex)) manuscripts.
The harness calls these *Stage A* and *Stage B*, respectively. Its Stage B is **not**
Part B of the repository roadmap (the uncut repulsive Riesz result).

The short main result and its non-vacuity theorem are in
[`CoulombCutoff/MainTheorem.lean`](CoulombCutoff/MainTheorem.lean).
The long headline theorems (`long_main_holds`, `paths_holds`, `log_correction_holds`,
`visits_holds`, `fluct_holds`) are in [`MainTheoremLong.lean`](CoulombCutoff/MainTheoremLong.lean);
the remarks and the sharpness results of the long manuscript are in
[`Long/S1Intro`](CoulombCutoff/Long/S1Intro) and [`Long/S6Visits`](CoulombCutoff/Long/S6Visits), and
[`Long/NonVacuity.lean`](CoulombCutoff/Long/NonVacuity.lean) proves that their hypotheses can be satisfied.

Further consequences: the limit of the number of encounters (`encounterCountLimit_holds`) and the convergence of the fluctuations on path
space (`fluctuationPathLimit_holds`) for the short datum, in [`Long/Consequences`](CoulombCutoff/Long/Consequences), and the bump density as a
long datum (`bump_isLongDatum`, [`Long/S1Intro/BumpDatum.lean`](CoulombCutoff/Long/S1Intro/BumpDatum.lean)).

[`Challenge.lean`](Challenge.lean) states the short main result with Mathlib's notions and sixteen definitions, without
importing the library; it ends with a deliberate `sorry`. [`Solution.lean`](Solution.lean) proves that same statement
(`scripts/check-solution-text.py` compares the two texts). So one file is enough to see what is claimed.

Both manuscripts are formalised without `sorry`, and the audited theorems depend only on Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Where a Lean statement differs
from the text, its docstring says how; the decisions are in [`harness/DECISIONS.md`](harness/DECISIONS.md).

## Check the results

With the pinned Lean and Mathlib installed, run from this directory:

```sh
LAKE=lake bash scripts/audit-rev4.sh   # short manuscript
LAKE=lake bash scripts/audit-rev3.sh   # long manuscript
```

Omit `LAKE=lake` to use the project's local bootstrap wrapper. Each script builds its theorems
and rejects any axiom outside Lean's standard three. The scripts do not check that the statements
correspond to the manuscripts: that was the subject of the audits recorded in
[`harness/notes`](harness/notes).
