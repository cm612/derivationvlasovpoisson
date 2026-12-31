# Orders to Team B: second companion paper of Part C (`VPFP-tracking.tex`)

Written only by the chief. Branch: `team-b/tracking`, created from `main`. Reports: `REPORTS.md` in this directory, on that branch.
You are in charge of the work between the gates. The chief reads the repository **only at the gates**, or for a blocker of kind S1.

## Rules
1. Read `PLAN.md` (this directory), `VPFPChaos/Tracking/Statements.lean` and `../../CLAUDE.md` first. Statements.lean is frozen.
2. Dependencies: Mathlib, Part A (`coulomb_cutoff`), Part C. Only the axioms `propext`, `Classical.choice`, `Quot.sound`. Forbidden: `axiom`, `opaque`,
   `unsafe`, `extern`, `partial def`, `implemented_by`, `native_decide`, `lake update`, `import Mathlib`. No Mathlib name without a check that it exists.
3. New files only, in `VPFPChaos/Tracking/`; one prefix per block for lemma names (`trkA2_…`); at most 450 lines a file unless one proof needs more.
   `maxHeartbeats` only with `… in`, at most 800000.
4. Unfinished lemmas may contain `sorry` on the branch, only in files called `Open*.lean`. Finished files never import an `Open*` file.
5. Every accepted file is compiled and its axioms are printed by someone other than its writer. Never accept a proof from a report alone.
6. A statement of a block may be changed by you, with an entry in `DECISIONS.md` (this directory), as long as the blocks which use it still close.
   If the text of the paper seems wrong, give the smallest counterexample or the exact failing step, and go on with another block.
7. Never force-push, never push to `main`, never touch other branches, never edit the TeX files.

## Gates
Before each gate run `harness/tracking/check.sh` and paste its last lines into the report.

* **Gate 1: interfaces.** One file per block, `Tracking/Interface/<Id>.lean`, with the exact Lean statement of each target of the plan as a `def … : Prop`
  (no proofs), and `Tracking/Interface/Assembly.lean` with a **proved** theorem: all interface propositions together imply `AllClaims`. In the same period
  prove the independent blocks L, S1, S2, A1. A block is not started in earnest before its interface is written.
* **Gate 2: the core.** H1–H4, A2–A4, F1–F3 proved, that is `eq:joint`, `eq:exp`, `eq:point`, `eq:stop`.
* **Gate 3: the end.** `Tracking/Claims.lean` with `theorem all_claims : AllClaims` and no `Open*` file left.

Do not wait at a gate: push, report, continue with blocks which do not depend on the answer.

## Report format (at most 40 lines per gate)
```
## <UTC date and time> Gate <n>
commit: …            check.sh: PASS / FAIL (last lines)
proved: <ids>        open: <ids with one line each>
changed statements: <id: old → new, reason>
questions: <at most 3, each with your recommendation>
```
