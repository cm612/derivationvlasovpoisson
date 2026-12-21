# Lean formalisation of Part A

This package covers **Part A** of the [repository roadmap](../../README.md): the Coulomb
and gravitational mean-field limit below the square-root cutoff, in the short
([rev4](../Coulomb-cutoff-rev4.tex)) and long ([rev3](../Coulomb-cutoff-rev3.tex)) manuscripts.
The harness calls these *Stage A* and *Stage B*, respectively. Its Stage B is **not**
Part B of the repository roadmap (the uncut repulsive Riesz result).

The short main result and its non-vacuity theorem are in
[`CoulombCutoff/MainTheorem.lean`](CoulombCutoff/MainTheorem.lean).
The long headline statements are assembled in
[`MainTheoremLong.lean`](CoulombCutoff/MainTheoremLong.lean), but their proofs still rely on
unfinished lemmas. A successful package build alone does not discharge those obligations.

## Check the short result

With the pinned Lean and Mathlib installed, run from this directory:

```sh
LAKE=lake bash scripts/audit-rev4.sh
```

Omit `LAKE=lake` to use the project's local bootstrap wrapper. The scoped audit builds
the short theorem, its non-vacuity result and the fluctuation result, and rejects any
axiom dependencies outside Lean's standard three. It is not the combined release
audit and does not check the correspondence of every theorem to the manuscripts.

The remaining proof obligations are tracked in [`harness/STATUS.md`](harness/STATUS.md).
