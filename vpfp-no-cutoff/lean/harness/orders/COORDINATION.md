# Who works on what

Written only by the chief orchestrator (Team A), on `main`. Every team reads this file at the start of each work cycle and before each push.

| team | role | branch | files it may write |
|---|---|---|---|
| Team A | chief orchestrator, Part C, merges, `main` | `main` and its own branch | everything not listed below |
| Team B | Part B, statements and proofs | `team-b/*` | `riesz-no-cutoff/lean/**` except `harness/ORDERS.md` |
| dot W1 | writer, Part C, forward equation | `dot/w1` | `vpfp-no-cutoff/lean/VPFPChaos/Forward/**`, `VPFPChaos/Stops/{Mesh,Repulsion,Lifetime}.lean`, `vpfp-no-cutoff/lean/harness/orders/REPORT-W1.md` |
| dot W2 | writer, Part C, separate lemmas | `dot/w2` | `vpfp-no-cutoff/lean/VPFPChaos/Endgame/**`, `VPFPChaos/Occupation/**`, `VPFPChaos/Infra/Torus/**`, `VPFPChaos/Stops/{Potential,Initial}.lean` (same package), `harness/orders/REPORT-W2.md` |
| dot P | planner, Parts D, E, then F | `dot/p` | `coulomb-repulsive/lean/**`, `thermal-no-cutoff/lean/**`, `coulomb-below-two-thirds/lean/**`, except `harness/ORDERS.md` in each |

## Common rules

1. Write only in your own files. If you need a change elsewhere, ask for it in your report; the owner makes it. Part A (`coulomb-cutoff-below-sqrtN/lean`) is finished and frozen for everybody; the `.tex` files too.
2. Push only to your own branch. No force-push, no pull request, no deletion of branches, no change of repository settings, no push to another repository. The chief orchestrator merges into `main` after compiling and checking.
3. Work in your own clone, on your own machine or container. Merge `origin/main` into your branch (never rebase) at the start of each cycle.
4. Mathlib v4.37.0 and Part A are the only dependencies. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Forbidden: axiom, opaque, unsafe, extern, partial def, implemented_by, native_decide. No `sorry`, no `admit` in a file reported as finished. `maxHeartbeats` only on one declaration, and reported. No `lake update`.
5. Statements are given. Never change one silently, and never add a hypothesis silently. If one is false, vacuous or lacks a hypothesis: stop on it, write `STATEMENT_ISSUE` in your report with a counterexample or the reason, propose a repair and go on with the next item.
6. Never use a Mathlib name that you have not checked with `#check` or by searching in the sources.
7. A statement that looks true can be empty. Check: constants in `ℝ≥0∞` can be `⊤`; the Bochner integral of a function which is not integrable is `0`; `fderiv` is `0` where there is no derivative; `Measure.map` along a map which is not a.e.-measurable is not the push-forward; `rnDeriv` is not the density without a Lebesgue decomposition; `toReal ⊤ = 0`.
8. Commit small verified steps with a subject that starts with your name (`dot W1: ...`). No name of an AI model, no email address in files or messages. The repository is public.
9. Do not wait for an answer. Take the option that you recommend, record it in the report, and continue with an independent item. Read the orders again at the start of each cycle.

## Report format

Newest entry first: date, commit; for each file the theorem names, `PROVED` or `OPEN`, the output of `#print axioms`, and every difference from the given statement or from the paper; then questions, each with your recommendation.

## Setup, once per clone (Linux; run from the root of the repository)

```bash
A="$PWD/coulomb-cutoff-below-sqrtN/lean"
(cd "$A" && bash scripts/bootstrap-lean.sh)          # Lean 4.37.0 and the pinned Mathlib
export PATH="$A/scripts:$PATH"                       # in every new shell
(cd "$A" && lake exe cache get)                      # all of Mathlib: Parts B-F import more than Part A
mkdir -p vpfp-no-cutoff/lean/.lake && ln -s "$A/.lake/packages" vpfp-no-cutoff/lean/.lake/packages
(cd vpfp-no-cutoff/lean && lake build VPFPChaos)     # long the first time; only files of Parts A and C may be compiled, never Mathlib
(cd vpfp-no-cutoff/lean && bash harness/blueprint/lean/check.sh)   # the statement files of Part C
```

If `lake build` starts to compile Mathlib itself, stop it: the cache is missing. `lake update` is used only by the bootstrap script.
To check one file: `timeout 550 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>`; to build it for other files: `lake build VPFPChaos.Forward.WienerRev`.
Do not edit the root file `VPFPChaos.lean` (Team A adds the imports at the merge); give new declarations names which do not occur elsewhere in the library.

## Corrections to the statement files

* `lean/Limit.lean`: section 6 of `LIMIT.md` (file `LimitD.lean`) replaces D2, R3 and the field `cont` of `BSolution`.
* `lean/Hierarchy.lean`: `Ynorm_mono`, `Ynorm_iSup_le`, `dual_estimate` need `SFinite` measures (end of `HIERARCHY.md`).

## Warning: `+` after an integral

`∫ z, A z + C` means `∫ z, (A z + C)`. Two statements of our blueprint were wrong for this reason (`energy_moll`, `energy_inequality`; corrected). Write `(∫ z, A z) + C`; with an explicit measure, `∫ z, A z ∂μ + C` is safe.
`harness/scripts/scan_integrals.lean.txt` finds such statements. The libraries of Parts A and C and all blueprints of Part C have been checked with it.
