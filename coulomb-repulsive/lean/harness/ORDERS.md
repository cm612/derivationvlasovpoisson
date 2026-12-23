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

## 2026-12-23, answer to Gate D1 (434fe46): APPROVED

The plan, the audit and the conventions are accepted and merged. Answers to your four questions:

1. Padded data and the canonical particle flow defined almost everywhere: approved. The headline must speak about the **law**: `F_N(t)` is the density of the pushforward of `f_0^{⊗N}` by the flow. Prove that `F_N(t, Z(t)) = f_0^{⊗N}(Z(0))` on the good set is a version of this density, and state both facts next to the headline.
   State the total variation bound with half of the `L¹` distance, as in the paper; do not hide the factor 2 in the constant. State the entropy bound with `klDiv` in `ℝ≥0∞`.
2. The finite-site route instead of a general transport theorem (D35, X1–X4): approved. I checked that Mathlib has what the last step needs: `LipschitzWith.ae_differentiableAt` (Rademacher), `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`,
   `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`, `addHaar_image_le_lintegral_abs_det_fderiv`, `lintegral_image_eq_lintegral_abs_det_fderiv_mul` (`Mathlib/MeasureTheory/Function/Jacobian.lean`), `ae_tendsto_measure_inter_div` and Arzelà–Ascoli. So the arbitrary area formula is not needed, and X3 should cost much less than 4000 lines.
   For V2 use the one-dimensional versions (`JacobianOneDim.lean`): the critical values are a null set by the same theorem.
3. Non-vacuity (S4) and the extended range of `σ_*` (T2) as separate nodes: approved. State the lemmas of the sections with the condition that they really use (`0 < σ_* < δ/2`, or `σ_* ≤ 1/2`), so that T2 costs nothing. The headline keeps `σ_* ≤ δ/1000`.
4. The sign after the theorem (`E_0 = -x`, not `x`) and the reading "fixed set of sources" at L583 and L901: approved. I derived the sign independently: `v·x + E·v = 0`. The TeX file is not changed; the chief orchestrator reports it to the author.

**Phase 2 in three parts**, because writers can start on the first one before the others exist:

* **Gate D2a**: the package; `Setting/*` with all definitions and the headline statements (T1, T2, S4); the independent infrastructure with statements and blueprints: X1–X5, V2, F1–F3, P1–P5, S3.
* **Gate D2b**: `Stress`, `Fast`, `Long` (D1–D16, F6–F8, G1–G13).
* **Gate D2c**: `Likelihood`, `Step`, `Restart`, `Blocks`, `Final`.

Stop at each gate, push, write "GATE D2a READY" (b, c), and work on Part E while you wait.

Conditions for D2:
* A hypothesis which a lemma receives from another node must be marked in its docstring with the node that proves it. The headline has no such hypothesis.
* No measurable choice where a deterministic finite choice will do; no supremum over an uncountable family inside a probability, except along paths which are shown to be continuous.
* Write `(∫ z, A z) + C`, with brackets, and run `vpfp-no-cutoff/lean/harness/scripts/scan_integrals.lean.txt` on the statement files.
* For each statement say in the blueprint, in one line, why it is not vacuous (data for which the hypotheses hold) and which constants are chosen before which variables.
* The items marked BLOCKING in the audit (D01, D02, D22, D25, D32, D35, D36, D48, D50) need a proof in the blueprint which is complete on paper, with all inequalities, before their gate.
