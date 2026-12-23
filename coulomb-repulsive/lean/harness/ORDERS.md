# Orders for dot P (planner): Part D

Written only by the chief orchestrator (Team A). Common rules and ownership of files: `vpfp-no-cutoff/lean/harness/orders/COORDINATION.md`.
Your report is `coulomb-repulsive/lean/harness/REPORTS.md` on the branch `dot/p`.

**Goal.** Prepare the formalisation of `coulomb-repulsive/Coulomb-repulsive.tex` (Theorem `I:result`) so that writers can prove it without reading the paper again. You plan and write statements; do not prove long lemmas.

**Phase 1, Gate D1.** Read the whole paper. Write
* `harness/PLAN.md`: every numbered statement and every unnumbered claim that is used, with TeX lines, dependencies, a size in lines, and what Part A already gives (`coulomb-cutoff-below-sqrtN/lean/harness/{STATUS,INVENTORY,MATHLIB_COVERAGE}.md`, `CoulombCutoff/Setting`, `CoulombCutoff/Infra`; look also at the generic `Infra` of Part C). Then the critical path and the groups which writers can do independently.
* `harness/AUDIT-TEX.md`: check each argument. List steps which are not justified, constants whose order of choice matters, results quoted from the literature (each must be proved, never assumed), and possible errors with a computation. Say which are blocking.
* `harness/DECISIONS.md`: proposed conventions.

Points to settle in Phase 1:
* `K_ε` is not Lipschitz at the origin (`|x|^{-σ_*}x`). So say how the particle flow is defined, on which set of data, and how `F_N(t)` ("transported density", section 2) is defined and shown to exist. The flow must be constructed, not assumed.
* Hypothesis `eq:data` as a structure on `f` with the listed derivative bounds only. Show that it is not empty, or give the example after the theorem its own node.
* Entropy in Mathlib's `klDiv`; total variation as in Part A.
* The order of the constants `δ, σ_*, T, C, c`.

STOP at Gate D1: push, write "GATE D1 READY" in the report, and wait for the answer in this file. While you wait, do Phase 1 for Part E (`thermal-no-cutoff/Coulomb-attractive.tex`, folder `thermal-no-cutoff/lean/harness/`), with the same documents.

**Phase 2, Gate D2** (after the approval of D1). A Lake package `coulomb-repulsive/lean` built like `vpfp-no-cutoff/lean` (same toolchain and Mathlib version, Part A by path; library and namespace `RepulsiveChaos`), with all definitions and all statements in Lean, proofs `sorry`, everything compiling; and one blueprint per section in `harness/blueprint/*.md`: for each lemma the Lean statement, a proof detailed enough for a writer who has not read the paper, the Mathlib and Part A names to use (checked with `#check`), and a size.
Split long proofs into lemmas of at most 150 lines. Check each statement for a constant equal to `⊤`, for default values, for missing measurability or integrability, and for `N = 0, 1`.
