# dot P report

## 2026-12-23 — Gate D2a

GATE D2a READY

Approved D1 decisions implemented; base main at 5151729b31e47e876d8594702218d0ecfff21a69 (merged into dot/p). This is a statement/blueprint gate, not a completed proof claim.

* Pinned Lean 4.37.0 and the existing Mathlib pin; dependency Part A by path. New RepulsiveChaos library: Setting/Basic, Setting/Law, Infra/Flow, Infra/Scales, Infra/Product, Infra/Convex, Infra/Coarea.
* T1/T2/S4, exact law/density and half-TV conventions, ENNReal KL/N, padded datum, canonical a.e. flow, F1–F3, S3, X1–X5, V2 and P1–P5 statements. 58 OPEN proof declarations; pair_glz is already proved using Part A. No new axiom or assumed headline proof.
* Six detailed blueprints (SETTING, FLOW, SCALES, PRODUCT, CONVEX, COAREA), including the exact Lean statements, witnesses/constant order, construction of a.e. group and transported density (D01/D02), finite-site convex support and proximal a.e. expansion/determinant integrability (D35), and critical-value/coarea/enumeration arguments (V2). Writers should split proof roadmaps into sublemmas ≤150 lines; the roadmap line totals are estimates, not proof claims.
* Verification: lake build RepulsiveChaos succeeded (6707 jobs); #print axioms for 127 named declarations, only propext, Classical.choice, Quot.sound and the 58 explicit OPEN sorryAx; pair_glz and all new public definitions have no sorryAx. Checked API names in blueprint/lean/Names.lean; outputs AXIOMS-D2a.txt and NAMES-D2a.txt. Adapted common integral scanner: 149 scanned, 0 suspicious (INTEGRALS-D2a.txt).
* No edits to ORDERS, Part A, Part C, or other writers' files. D2b/D2c not started. Main E1 approval now permits E2a while waiting for D2a review.


## 2026-12-23 — E1 follow-up

D1 pushed at 434fe464616c5bbb06785d76f361bd74099cbc37. E1 plan, audit and decisions now in thermal-no-cutoff/lean/harness/ with GATE E1 READY in its report. Await D1 decision on main; no statement code written.

## 2026-12-23 — Gate D1

GATE D1 READY

Base read: 49f882e35530c59b92b0d1c6b6751d745275f5d4; this report is included in the D1 checkpoint (its commit SHA is the enclosing Git commit, not a self-referential hash).

* PLAN.md — complete Phase 1 inventory, source ranges, dependency and size estimates, reusable source names, critical path and parallel groups.
* AUDIT-TEX.md — 53 audit items, exact exponent ledger, STATEMENT_ISSUE: identified sign typo (nonstationarity example requires E=-x), fixed-prescribed-set qualification, and major proof obligations. No theorem counterexample established. Highest risk: a.e. flow/density, fourth-order nonvacuity, sharp-core Taylor, coarea, new convex-transport/determinant theory, long excursion radial/weighted geometry. Proposed constructive finite-site dual plus compactness and proximal/Alexandrov/area proof, not a new hypothesis.
* DECISIONS.md — conventions and recommendations for approval. No Lean declaration written, so build/axiom audit not applicable at D1. All mathematical proof nodes OPEN pending phase 2/3. No frozen/shared file changed.

Request chief approval of D1 decisions before D2. Work now moves to independent E1 while awaiting ORDERS.md on main.
