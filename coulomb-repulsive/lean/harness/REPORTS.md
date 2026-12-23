# dot P report

## 2026-12-23 — S3 PROVED while waiting for gate review

Under the D2a follow-up order to take Infra/Scales first while waiting, all four existing public statements are proved, unchanged: log_power_small, primary_scale_gaps, block_scale_gaps, secondary_scale_gaps. Proof code in Infra/Scales/Proofs.lean; Scales.lean imports it and references the checked proofs. RawPowerSmall is exactly the definitional expansion of PowerSmall to avoid cyclic import; public predicate and statements unchanged. Normalize charge, scattering, coreM, block scales as explicit real powers, combine exponents by checked rational algebra; positive gains for sums use their minimum. Log proof uses a=gamma/k for k>0 and exact log(x^a) bound; ceil proof chooses explicit natural thresholds from C^(1/a) (no unproved eventual lemma).

Verification: lake build RepulsiveChaos succeeded (6731 jobs). #print axioms of all four public statements and their proof declarations: only [propext, Classical.choice, Quot.sound], no sorryAx. Full outputs in AXIOMS-S3.txt and AXIOMS-S3-helpers.txt (helper proof source checked with #print axioms in a scratch copy). Integral scanner: 540 scanned, 0 suspicious. No edits to other mathematical nodes. E2a submitted at 17ca102969bd129f8191560bbfa84e73f2e0f698 and D2b at 34249a750b831552c5177c59f1630927f630e6f4; waiting for the chief's gate answers.


## 2026-12-23 — Gate D2b

GATE D2b READY

Chief D2a corrections on main incorporated. Base 93bc6196ee8fa2874fe2bb3257b75b9ee045ef6a; subsequent main changes synced. This is a statement/blueprint gate, not a claim of completed proofs.

* Implemented D1–D16, F6–F8, G1–G13 in the new Stress, Fast and Long modules. Exact dimensionless fixed-final-set data; full-force embedding and actual occupation input; extended J and level sums until proved finite; constructed constant-order interfaces. All 58 named theorem declarations OPEN, no sorry in definitions. Main theorem not changed.
* BLOCKING-D2b.md gives the four prerequisite expanded derivations D22/D25/D32/D36, written before statements; LONG.md also completes D48 and D50 calculations. STRESS.md, FAST.md, LONG.md detail the proof routes, exact Lean declarations, per-theorem witness and constant order, and subdivision targets.
* Verification: lake build RepulsiveChaos succeeded (6729 jobs). #print axioms of all 237 new named declarations: 58 OPEN proofs with sorryAx and only standard propext, Classical.choice, Quot.sound otherwise. All definitions have no sorryAx. AXIOMS-D2b.txt has full per-declaration output. Names-D2b.lean and NAMES-D2b.txt checked API signatures, including actual absolutely-continuous FTC. Adapted common integral scanner: 523 scanned, 0 suspicious (INTEGRALS-D2b.txt).
* Differences/clarifications: stressJ extended ENNReal, conversion only after D3a; AC velocities specified by integral ODE; frame families finite; cube sets actual filters; full dynamics represented with embedding of selected labels and exact exterior force; metric curve increment stated in ENNReal to avoid default if derivative only L1; smooth tests use approved (⊤ : ℕ∞) via AdmissibleTest; all constants before actual data. No new hypotheses in main theorem.
* No edits to ORDERS, D2a proof files, Part A, Part C, or E this checkpoint. D2c is not started. E2a draft held locally pending this gate; after submission continue E2a per chief.

### Exact declaration inventory (all OPEN; full axiom dependencies in evidence file)
* Stress/Correction.lean: stress_chord_bound, correction_primitive_facts, pair_correction_bound, transition_correction_bound, stress_action_bound, chord_slack.
* Stress/Pressure.lean: projected_stress_facts, projected_determinant_bound, cube_matrix_identity, cube_pressure_bound, cube_plane_bound, stress_line_fast, stress_line_mix, stress_three_budgets, stress_continuation.
* Stress/Setting.lean: action_facts, excursion_budget_facts.
* Stress/Work.lean: growing_work_bound, removable_work_bound.
* Fast/Metric.lean: softmax_test_facts, convex_gap_metric, marked_metric_bound, trim_frame_budget.
* Fast/Passages.lean: active_duration_finite, fast_ranks, fast_exterior_discard, fast_speed_geometry, impact_geometry, weighted_triple_tensor, fast_impact_budget, fast_passage_bound.
* Long/Affine.lean: group_cost_sum, group_gap_bound, group_width_price, long_angle_bound, long_passage_bound.
* Long/ChordLength.lean: affine_green_error, green_neumann, radial_repulsion_lower, convex_shell_time, radial_groundstate_transform.
* Long/Endgame.lean: negative_from_occupation, prefix_input_from_occupation, block_work_rescaled.
* Long/Groups.lean: finite_centre_chains, direction_law_facts, direction_chain_bound, group_midpoint_facts, group_tent_facts, group_observer_bound.
* Long/Observations.lean: tent_height_facts, long_or_fast, observation_mass, observation_incidence, long_discard_budget, full_relative_force, long_chord_lower, observation_normalization.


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
