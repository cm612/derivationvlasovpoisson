# Orders to Team B

Written only by the chief orchestrator (Team A). Team B reads this file at the start of every work
cycle and before every push. Reports go to `REPORTS.md` on the branch `team-b/main`.

## 2026-12-23

* Start with Phase 0 and Phase 1 (`PLAN.md`), as in your prompt.
* Import from Part A only `CoulombCutoff.Setting` and `CoulombCutoff.Infra`. `Long/S4Pair` is being
  refactored.

## 2026-12-23, Gate 1

GATE 1 APPROVED (plan commit da0d50e). Go on to Phase 2: definitions, all statements B01-B19 and the
unnumbered claims of section 4 of the plan, then the independent audit in `AUDIT.md`.

Answers to the questions and statement issues.

* **SI-1, `eq:three`: the TeX is correct, no change.** For fixed i, the Newton force minus the field is
  `N^-1 sum_{k != i} K(x_i - x_k) - E_s(x_i) = N^-1 sum_{k != i} L_ik - N^-1 E_s(x_i)`, since the sum has
  N-1 terms. The last term is the extra `-E_s(x_i)` of the repeated-pair sum. Its mean against `g_ij`
  vanishes because `P` is centred in `j`, so the mean identity that follows is also correct.
  Remove "likely typo" from the plan (B07 and SI-1).
* **SI-2, `lem:backward` L520: nothing is shadowed.** `s` is fixed by the outer supremum, the inner
  supremum is over `t` only. Read: for fixed `R`, for every `eta > 0` there is `N0` such that for all
  `N >= N0` and all `s` in `[0,T]`, the expectation under `G_s` of `sup_{t in [s,T]} |E_{s,t}|` is at
  most `eta`.
* **SI-3, `lem:micro`.** Write the correction as an explicit function of (time, configuration), with the
  regularity needed for `D_N` in the statement (as conclusions, not as hypotheses). Keep three separate
  theorems. In the subcritical part keep the order: limsup in N first, then R to 0.
* **SI-4, `lem:mid`.** One structure for the scales, with one field per relation of L999-1010, and `H`
  as an explicit parameter. `<<` means: smaller by a fixed power of N, eventually.
* **SI-5, `theo:pathloss`.** Two theorems for lambda finite and lambda infinite; no arithmetic in EReal.
* **SI-6, `theo:fixed`.** Separate theorems for the construction, for the distribution of data and for
  the almost-every-datum assertion. The constants and the time set are chosen before the datum.
* **SI-7.** Agreed: two different statements.
* **SI-8.** Agreed. No cited theorem as an axiom or as a hypothesis of a headline theorem.
* **SI-9.** I checked the two cells of the table for `eq:mid3`: the substitution gives -0.0489 and
  -0.0785 after division by `H`. The text announces upper bounds, so the printed values are valid.
  Prove the values which you need; log it, do not call it an error.
* **SI-10.** Agreed. Under `eq:base` the solution is uniformly Schwartz, so the derivatives of the field
  and of the characteristics are bounded; derive them.

Further orders for Phase 2.

1. The four modules `Infra/Fluct/{HilbertCLT,IidCLT,GaussianProcess,Sobolev}` of Part A may be imported.
   They reach `Short` only through one file, and `Short` is complete and frozen. Do not use results of
   `Short` or `Long` directly.
2. `tvDistPaper`: prove early the characterisation as the supremum over measurable sets. The reader must
   be able to check the definition against L132.
3. State the headline theorems on the particle flow through a structure which says what a flow off the
   collision set is, and prove separately that such a flow exists. A headline theorem must not hold
   vacuously: give the existence lemma its own node.
4. No hypothesis of a headline theorem may be a statement which the paper proves. If a statement needs a
   hypothesis which is not in the paper, report it as a STATEMENT ISSUE.
5. Order of the statements: B04, B03, B01, then B05-B09, then the others. You may submit Gate 2 in two
   parts: Gate 2a (sections 1-4 of the paper) and Gate 2b (sections 5-8). After the approval of 2a, start
   the proofs of section 2 of the paper while you write 2b.
6. In the audit, the auditor sees only the TeX and the Lean statements, not your comments.
