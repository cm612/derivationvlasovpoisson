# dot P report


## 2026-12-23 — dot W1: F3 density and Flow interface integration

**PROVED**: `Infra/Flow/Density.lean`, exact `particleFlow_facts` and `particleLaw_density`, now connected in `Infra/Flow.lean` as requested. Definitions moved once to `Infra/Flow/Defs.lean`; Core, Regular, Tube, Good and Density prove the `_proof` declarations and the original interface proves them by reference. Text comparison of all 16 theorem signatures with the frozen interface: identical (including the remaining open reference-flow theorem). Build `lake build RepulsiveChaos.Infra.Flow` succeeded (6582 jobs).

Independent imported-file axiom audit: all 15 closed interface theorems — coreForce_bound, coreForce_secant, continuedForce_bound, regular_trajectory_exists_unique, regularFlow_facts, collisionTube_bound, safeWindow_agreement, goodInitial_characterize, particleFlow_facts, particleLaw_density, core_inner_derivative, core_outer_derivative, coreForce_odd, safeWindow_aeeventually, particleFlow_eventually — exactly `[propext, Classical.choice, Quot.sound]`. The pre-existing open `referenceFlow_exists` is the sole remaining sorryAx in this interface; no new placeholders.

Unique entire flow gives invariant good set, group law and permutation symmetry everywhere, identity off good. The modified regularized maps that equal identity off good are Borel and eventually exactly equal to the singular group at every point in time/configuration, so the joint map is Borel. For each time, a.e. eventual equality on increasing tail sets bounds the volume of a Borel preimage by its original volume. Inverse group gives reverse inequality, hence exact volume preservation. Pushforward of the product initial density by the resulting measurable equivalence is the density given in the statement; conullness permits using zero off the good set, and the exact group gives the value along each good trajectory. No extra regularity assumption. Next `Reference.lean` (referenceFlow_exists), then A05–A08 assigned in `Likelihood/Outer.lean`.


## 2026-12-23 — GATE D2c READY (statement gate; proofs OPEN)

Chief approvals D2b/E2a/S3 merged from main 3630135, second paper proof review and latest conditions merged from main 9985319. No changes to approved D2a/D2b/S3 statements, no edits to other teams' files. F1a merged; F §5 checkpoint d903280 remains on this branch. Resume F §§6 onward while D2c review proceeds.

* Added 16 modules across Likelihood (F4–F5/A01–A08), Step (C1–C12, V1), Restart (L1–L8), Blocks (B1–B9 and nominal bump interface), Final (E1/T2). 58 theorem bodies deliberately OPEN, not proved; all definitions are explicit. Exact theorem statements, proof routes, witness and constants in blueprint/LIKELIHOOD.md, STEP.md, RESTART.md, BLOCKS.md, FINAL.md. D2C-INTERFACES.md lists every premise / supplying node.
* Build: pinned Lean 4.37.0, Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. With frozen Part A bootstrap and full cache, lake build RepulsiveChaos succeeded (6887 jobs); only existing lints and OPEN warnings. No Mathlib compiled from source. lake env lean on Axioms-D2c.lean reports 192 named declarations; EXACTLY the 58 OPEN theorems contain sorryAx, otherwise only propext, Classical.choice, Quot.sound (or no axioms); no definitions depend on sorryAx. Names-D2c.lean checked Part A/D API; INTEGRALS-D2c.txt: scanned 846, suspicious 0.
* D25 Taylor only small w, exports |P| and derivative cap at arbitrary marks for two-array large increments. B1 block_absolute_and_score quantifies over every fixed Cext before output C; regular geometry/crossing constants before C0. No circular dependence on velocity-entry threshold.
* **Precise extra interface (not a change):** D15 p.T≥k and freeCoordinate p.T are insufficient on truncated block prefixes whose bumps use nominal HW. Blocks/Rescale introduces nominal_removable_bound, with p.T≤Tnom, k≤Tnom. Complete paper adaptation in D2C-INTERFACES.md: normalize by Tnom, split jumps at r>Tnom and use k/Tnom≤1, no continuation past prefix. Former D15 statement untouched. Score rescaling explicit time extension off padded window.
* Final/Main.lean repulsive_main_from_plan has exactly T2 hypotheses and MainConclusion (T1 restricts σ), not using original OPEN headline. To insert proof chief should split Law definitions from original theorem declaration or move declaration downstream, to avoid circular imports. Statement unchanged. No extra premise on stress/entry/flow or likelihood event in final theorem.

All OPEN declarations by module (statement names, transitive axioms individually in AXIOMS-D2c.txt):

* RepulsiveChaos/Blocks/Endgame.lean: entryBump_exists, velocity_entry_charge, block_entry_count, growing_block_test, large_work_test — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Blocks/Impulse.lean: regular_crossing, radialLog_facts, mixed_impulse_bound — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Blocks/Rescale.lean: nominal_removable_bound, block_rescaling, block_absolute_and_score — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Blocks/Selection.lean: launch_group_test, construct_entries, regular_block_geometry — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Final/Main.lean: likelihood_stop_removed, entropy_likelihood_identity, entropy_to_marginals, repulsive_main_from_plan — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Likelihood/Average.lean: radialCutoff_exists, primitive_transport, characteristic_visit, primitive_shell_bounds, primitive_product_test — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Likelihood/Identity.lean: markLaw_facts, score_velocity_cancel, centredScore_facts, cutoff_mean_bias, likelihood_identity — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Likelihood/Outer.lean: outermost_test, middleGrad_bounds, middle_primitive_chain, middle_near_repeated_test, middle_distinct_test, exterior_integral — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Likelihood/Stop.lean: stopTime_facts, likelihood_transfer, transferred_tests, preStop_path_caps — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Restart/Assembly.lean: canonical_primitive_test, restart_step_test, inner_primitive_comparison — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Restart/Shells.lean: restart_shell_decompose, primitive_tiny_ball, shell_taylor — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Restart/Variations.lean: clipped_coefficient_test, shell_gradient_gram, repeated_source_mass, shell_variation_test — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Step/Comparison.lean: geometric_step_tests, comparison_from_prices, short_step_comparison — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Step/Geometry.lean: component_geometry, physical_component_measurable, exterior_step_test, cube_shape_test — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Step/Prices.lean: step_extrema_facts, relative_pair_comparison — OPEN; standard axioms + sorryAx for each.

* RepulsiveChaos/Step/Virial.lean: projected_virial — OPEN; standard axioms + sorryAx for each.

Recommend chief review nominal horizon variant plus exact quantifier order and continuity of prefix entry guards. F1 resumes from §6.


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

## 2026-12-23 — D proof P1 READY (per F ORDERS ffcf66f)
Completed `RepulsiveChaos.disjoint_tuple_test` without changing its statement, with proof in `RepulsiveChaos/Infra/Product/P1.lean` and exact wrapper in `Infra/Product.lean`. Reused checked, generic `CoulombCutoff.sum_disjoint_ge` and `lintegral_prod_indep` (not the fixed-arity theorem). Unweighted tuple product defines a single measurable event; arbitrary adaptive weights are handled deterministically. The zero-mean case is separate via a.e. vanishing. Empty coordinate supports are allowed.
Verification at pinned Lean 4.37.0/Mathlib v4.37.0: `lake build RepulsiveChaos.Infra.Product` succeeds, 6432 jobs, only the five unrelated existing OPEN declarations in Product. `lake env lean /tmp/p1-axioms.lean` succeeds:
```
'RepulsiveChaos.disjoint_tuple_test_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.disjoint_tuple_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pair_glz' depends on axioms: [propext, Classical.choice, Quot.sound]
```
P4 was checked wrapper already. Next P2 measurable logarithmic row omissions; P3, P5, Coarea V1–V2 then F §§11–13. No F Lean work.

## 2026-12-23 — D proof P2 READY
Completed `RepulsiveChaos.omit_rows` with unchanged statement; `Infra/Product/P2.lean` contains independent proof. At each dyadic level maximize neighbour union surplus over the finite centre sets. Every retained row then has bounded threshold-neighbour cardinality and the removed union is small. For any fixed disjoint targets/centres, sum over target-to-centre assignments using checked generic `CoulombCutoff.pi_event_le`; binomial bound and union over cardinalities of centre sets give simultaneous surplus tail. Aggregate dyadic levels and choose the first valid subset using measurable Nat.find; no conditioning on adaptively chosen centres. Constants explicit, works for N≥2.
Pinned verification `lake build RepulsiveChaos.Infra.Product` succeeds 6458 jobs; four unrelated OPEN declarations (P3 and P5). `lake env lean /tmp/p2-axioms.lean` succeeds:
```
'RepulsiveChaos.omissionNeighbours' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omission_level_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omission_prescribed_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omission_fixed_centres' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omission_union_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omissionNeighbours_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omission_level_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omission_dyadic_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omit_rows_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.omit_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Next P3; no Part F Lean declarations. 

## 2026-12-23 — D proof P3 READY
Completed `RepulsiveChaos.two_time_mass` without changing statement or constant order; proof in `Infra/Product/P3.lean`. Derive spatial density integrability, Lipschitz/Hölder bound and field differentiability using checked kernelConv_C1_holder, then use data's uniform derivative bound. Co-moving position secant proven via two maximum norms on compact interval and the mean-value inequality, without variational derivative or bound on absolute velocities. Fixed-x velocity fibre lies in a ball of radius 4r/(s−t), with empty fibre separate; integrate volume and density, compare both single-time marginals by reference transport. All constants precede f,φ,z,y,r. Chief accepted and merged P1 on main (1fb9511); F later needs isolated exact statements for specified class-(iii) blockers.
Verification pinned Lean/Mathlib: `lake build RepulsiveChaos.Infra.Product` succeeds 6668 jobs; only unrelated three P5 OPEN declarations. `lake env lean /tmp/p3-axioms.lean` succeeds:
```
'RepulsiveChaos.local_position_secant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.repulsive_density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.repulsive_field_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.spatialBallConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.spatialBallConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.spatial_ball_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.reference_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.reference_position_secant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.repulsive_position_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.reference_joint_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.two_time_mass_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.two_time_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```
P4 checked earlier. Next P5 and V1/V2 per chief. No Part F statements.

## 2026-12-23 — D proof P5 READY; Product complete
Completed `conditional_signed_test`, `conditional_nonnegative_test`, `bad_colour_fraction` with unchanged statements, separate `Infra/Product/P5.lean`. Global nonnegative polynomials dominate the exponential only on tested samples; no truncation of centring/variance. Product Fubini and Markov, choose η=γ/16 and explicit eventual N^γ/8≥a+4, absorb both signed tails. Colour fraction Markov uses finite sum of measurable indicators.
Pinned verification: `lake build RepulsiveChaos.Infra.Product` succeeds 6670 jobs, **no remaining OPEN proofs in Product**. `lake env lean /tmp/p5-axioms.lean` succeeds:
```
'RepulsiveChaos.product_polynomial_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.signed_poly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.exp_le_signed_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.exp_le_positive_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.signed_polynomial_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.nonnegative_polynomial_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.conditional_test_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.two_tails_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.conditional_signed_test_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.conditional_nonnegative_test_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.bad_colour_fraction_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.conditional_signed_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.conditional_nonnegative_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.bad_colour_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Chief main a8b1189 accepted P2/P3 and assigned nine small nodes to Team A; I have not touched their files. Continue V2 Coarea and V1/projected_virial per assignments (check order on main), then remaining F1 and fully quantified specified blockers.

## 2026-12-23 — D proof V2 READY; Coarea complete
All six frozen Coarea theorems proved unchanged: criticalValues_null, deepExcursion_finite, level_coarea, excursions_enumerable, deep_exits_increment, crossing_pairs. Proof in `Infra/Coarea/V2.lean`; five original definitions moved unchanged to `Infra/Coarea/Defs.lean` to avoid duplicated definitions/circular imports (same layout as chief's Flow instruction); original statement module imports and refers to checked proofs.
Sard: Mathlib determinant-zero image. Deep finite: disjoint intervals and variation bound by slope. Weighted coarea: countable rational intervals on which derivative sign is fixed, disjointify and use measurable embedding per piece, then change variables, Tonelli including zero-derivative remainder. Excursions: monotone left/right endpoints from rational deep witness, smallest index for duplicate endpoints, finite representative set, measurable finite enumeration via order embedding. Exit increment uses a.e. regular levels and injective assignment to exit crossings. Complete crossings form compact discrete finite preimage, endpoint signs from local strict monotonicity, consecutive crossing pairing via IVT, at most two unmatched by sign/extremal indices.
Pinned verification `lake build RepulsiveChaos.Infra.Coarea` succeeds 6414 jobs, no sorry. `lake env lean /tmp/v2-axioms2.lean` exits 0; all 34 named declarations (including moved definitions and frozen wrappers) depend only on [propext, Classical.choice, Quot.sound]:
```
'RepulsiveChaos.criticalValues_null_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.deep_excursion_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.deep_excursion_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.deep_excursion_family_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.deepExcursion_finite_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regular_crossing_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.level_coarea_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.leftExcursionEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.rightExcursionEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.leftExcursionEnd_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.rightExcursionEnd_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.leftExcursionEnd_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.rightExcursionEnd_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.leftExcursionEnd_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.rightExcursionEnd_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.excursion_ends_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.excursions_enumerable_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.deep_exits_increment_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regular_crossing_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regular_crossings_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.complete_excursion_endpoint_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.below_of_no_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.crossing_pairs_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.DeepExcursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.CriticalValues' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regularCrossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.crossingWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.CompleteExcursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.criticalValues_null' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.deepExcursion_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.level_coarea' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.excursions_enumerable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.deep_exits_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.crossing_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Chief main 63d362d accepted P5; next V1/projected_virial. W1 is completing particleFlow_facts so no use of its open statement as a proof dependency. Will work on the independent deterministic projected virial first if actual-law interface still open.

## 2026-12-23 — V1 projected_virial READY
Completed frozen `projected_virial` in `Step/Virial/Proofs.lean`; exact wrapper in `Step/Virial.lean`, original four definitions relocated unchanged to `Step/Virial/Defs.lean`. Proof uses equivalent C¹ bounded rational tests sat(a,x)=x/(a+|x|), φ=sat(η,·)+sat(ε,·), ψ=U sat(U,·) with U=512ks; η is a positive lower bound on the finitely many distinct-pair separations on the compact interval. This avoids nonsmooth sign limit, and no control on absolute velocities enters. Establish odd-force ordered pair sum swap, third-label monotone term and derivative Lipschitz error, coordinate projection sum of squares, repulsive radial force and cap, slow/fast direct/transport split, absorption. Integrate each ordered pair exactly once on its final active interval using FTC, bound both endpoints; convert to original unordered work. Uses checked coreForce continuity and actual trajectory definition. Constant 200000 explicit, statement and all hypotheses unchanged.
Pinned `lake build RepulsiveChaos.Step.Virial` succeeds 6898 jobs; warnings elsewhere only and minor local linter warnings, no sorry in Virial. `lake env lean /tmp/virial-axioms.lean` exits 0; all 44 named definitions/theorems have only [propext, Classical.choice, Quot.sound]:
```
'RepulsiveChaos.virialSat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialSatDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialSat_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialSat_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialSat_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialSat_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialSatDeriv_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPhi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPhiD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPsiD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPhi_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPsi_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPhi_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPsiD_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPhi_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPsi_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPhi_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPsiD_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPsiD_slow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_accel_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_coordinate_force_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.coord_abs_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPair_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPairRate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_array_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_core_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_core_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_core_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_core_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_actual_trajectory' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPairTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPairTest_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virialPairTest_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_active_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_active_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_exterior_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.virial_uniform_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_virial_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.activeLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.physicalPairForce' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.physicalExterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.physicalWeightedWork' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_virial' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Latest chief main 888f6bd accepts Coarea V2, Flow closed except referenceFlow_exists. Per latest order next Stress/Pressure D8–D13; Part F paused until after Pressure. X1–X5 and Stress Setting/Correction proofs belong to other writers; no edits there. Will prove independent geometry and any downstream statement whose dependencies have passed axiom checks; if their transitive proofs are still OPEN, isolate conditional lemma proofs and report dependencies explicitly.
## 2026-12-23 — dot W1: S2 reference flow complete

`RepulsiveChaos.referenceFlow_exists` is proved, with the exact original statement, in `Infra/Flow/Reference.lean` and referenced by the frozen interface. The proof derives the spatial marginal's uniform $L^\infty$, mass, Lipschitz and $1/2$-Hölder bounds directly from the data; kernel elliptic regularity proves genuine differentiability of the field before using the stated derivative bound. Continuous clamped fields follow by dominated convergence, Scheffé, and the near/far convolution estimate. Every interior pair of times lies in a closed subwindow where a frozen global flow is available. ODE uniqueness on intersections glues these flows, including continuous dependence and Liouville. The PDE chain rule on the padded interval proves exactly the pushforward law. No global VP solution or additional differentiability assumption is used.
 
Pinned `lake build RepulsiveChaos.Infra.Flow`: successful (6692 jobs). `#print axioms RepulsiveChaos.referenceFlow_exists`: `[propext, Classical.choice, Quot.sound]`. The entire public Flow interface is now closed. Next: `Likelihood/Outer.lean` and `Likelihood/Stop.lean` (latest main eb06704).

## 2026-12-23 — dot W1: F5 complete (Likelihood/Stop)

All four frozen statements preserved verbatim, no sorry in `Likelihood/Stop.lean`. `stopTime_facts`: exact transported density on each good path, clamped measurable likelihood extension, compact first hit with inclusive endpoint, and measurable supremum over the compact subinterval (EReal). `likelihood_transfer`: pointwise density-ratio domination on the image of the pre-stop set, with zero particle density on the bad set. `transferred_tests`: deterministic grid union bound, joint measurable exceptional-time set, Tonelli and Markov; no product law at a random time. `preStop_path_caps`: exponential phase tail, polynomial previous-node grid, deterministic acceleration bound and path integration, conull good set. These proofs do not require the derivative part of F4 (the exact transported numerator suffices).

Pinned `lake build RepulsiveChaos.Likelihood.Stop` succeeded (6758 jobs). Direct axiom print for `stopTime_facts`, `likelihood_transfer`, `transferred_tests`, `preStop_path_caps`: each only `[propext, Classical.choice, Quot.sound]`. Latest orders 6f3daf7 accept S2 and authorize Outer/Stop. Next: A04–A08 in `Likelihood/Outer.lean`.
## 2026-12-23 — dot P: D8 partial, PSD/normalized spatial kernel and joint action supremum

All 15 original Pressure definitions moved verbatim to `Stress/Pressure/Defs.lean`. Original theorem statements unchanged. New `Action.lean` proves the finite and countable sum of independently optimized frame actions is bounded by the single joint J (using exact sSup arithmetic, no selection measurability or optimizer). New `Kernel.lean` proves kernel continuity, compact support, nonnegativity, positive normalization and mass one, PSD rank-one cone closure and PSD of the projected stress. No OPEN interface used in these proofs (including the checked smooth-switch identity). Still required: D8 measurable/integrable matrix entries, translated-test convolution estimate, then determinant theorem X4 and cube/grid bounds. No changes to other writers' files. The original OPEN theorems in Pressure remain explicitly OPEN.

Pinned `lake build RepulsiveChaos.Stress.Pressure`: successful (6632 jobs); exact transitive axiom output of all checked helpers and moved definitions:
```
'RepulsiveChaos.pressure_actionFamily_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frameActionSup_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frameActionSup_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_action_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_action_tsum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_PSD_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_PSD_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_PSD_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_PSD_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_PSD_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_switch_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_bump_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_bump_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_bump_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_bump_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_bump_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_bump_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_bump_integral_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaledStress_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_projectedStress_PSD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.spatialBump' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.spatialKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.timeCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.spaceCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projectedStress' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.frameActionSup' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cubeLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cubeVel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cubeForce' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cubeMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projectMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.mixedTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.slowCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.slowShellCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.prefixInput' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2026-12-23 — dot P: D8 determinant and D9 cube identity reductions

`Stress/Pressure/{Cube,Determinant}.lean`: order-preserving enumeration of the actual filtered label cube, exact projected velocity pair and force block identities, PSD of both 3D tensors, and determinant specializing the two dimension cases to a single uniform constant. The two frozen public statements are now proved by reference to these checked reductions, with the existing inputs `determinant_integrability`, `projected_stress_facts`, `cube_det_identity`. **The public theorems remain transitively OPEN**, not certified until those inputs close. No new axioms or new sorry, no changes to shared interfaces. All reduction lemmas themselves have standard axioms. The remaining analytic D8 input (entry integrability and translated tests) is next. 
Pinned `lake build RepulsiveChaos.Stress.Pressure`: successful (6636 jobs).
```
'RepulsiveChaos.pressure_spaceTime_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_sum_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_pair_sum_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_projected_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeVel_PSD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeForce_PSD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_pressure_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_velocity_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_det_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_determinant_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_determinant_bound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RepulsiveChaos.cube_matrix_identity' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RepulsiveChaos.determinant_integrability' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RepulsiveChaos.cube_det_identity' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_stress_facts' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

## 2026-12-23 — dot W1: A04 verified (outermost test)

`Likelihood/Outer/A04.lean` is finished and `outermost_test` in the frozen interface refers to its proof. Exactly the exterior physical force vanishes inside the averaging ball, is dominated by the Coulomb force, and has square majorant $16(\tau+|x|)^{-4}$. Integrating with the bounded spatial marginal gives uniform absolute row and $O(1/\tau)$ square row bounds after centering. Schur and the checked GLZ moment theorem prove the stated confidence bound: choose $q=2ap$; $q\tau\ge1$ and $q\le N\tau^2$ once $N\ge(2a)^2$. The threshold constant is chosen before confidence $a$, as required, and the remaining $N_0$ may depend on $a$.

Pinned `lake build RepulsiveChaos.Likelihood.Outer`: successful (6808 jobs), `#print axioms RepulsiveChaos.outermost_test` and `outermost_test_proof`: only `[propext, Classical.choice, Quot.sound]`. All 6 frozen Outer statements unchanged. A04 proof file contains no sorry; five pre-existing open nodes A05–A08 remain in the interface. Next A05.
## 2026-12-23 — dot P: D8 entry measurability and integrability

New `Stress/Pressure/Meas.lean` checks continuity on the closed time slab (only the actual window is needed), dominated convergence for integration along the velocity/position chord, a uniform frame-position bound on that window, and compact support in time-space for every matrix entry. No global regularity or bound on spatial translations assumed. Thus PSD and both entry claims of `projected_stress_facts` are proved. Remaining clause is the translated Hessian test action bound; next use time-space measure-preserving equivalence and Fubini, preserving the admissible convex tests under spatial translations. These entry proofs have no OPEN dependencies.
Pinned `lake build RepulsiveChaos.Stress.Pressure`: successful (6638 jobs).
```
'RepulsiveChaos.pressure_timeCoord_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spaceCoord_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_projection_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spaceTime_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_velocityWeight_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_stressPsi_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_velocityWeight_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaled_time_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaledV_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaledR_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaledN_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaledStress_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frameZ_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frameH_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frameP_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_chord_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_chord_kernel_integral_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureRaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureRaw_entry_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_raw_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_entry_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spaceTime_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spaceCoord_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frame_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_raw_zero_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_entry_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2026-12-23 — dot P: D8 translation and generic Fubini

`Stress/Pressure/Translate.lean` proves the exact time-space Lebesgue equivalence, invariance of admissibility and Hessian under translation, outer-matrix trace identity, uniform Hessian quadratic bound, compact-domain Fubini, and generic `pressure_smear_swap` for any compact parameter domain (in particular actual time or time × chord parameter). All 21 declarations are independent of OPEN analytic inputs and checked. Next specialize the generic swap to the kinetic action and chord action, exchange the finite sums and chord/time integral, then use normalized kernel mass and the frame supremum. 
Pinned `lake build RepulsiveChaos.Stress.Pressure`: successful (6640 jobs).
```
'RepulsiveChaos.pressureCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCoordinates_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCoordinates_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCoordinates_preserving' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spacetime_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_translate_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_gradient_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_translate_hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_translate_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_translate_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_pairTrace_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_pairTrace_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_pairTrace_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_pairTrace_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_quad_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_quad_abs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_swap_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spacetime_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_zero_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_smear_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
```
## 2026-12-23 — dot W1: A05 regularity infrastructure

Verified `Likelihood/Outer/Regularity.lean` contains genuine jointly continuous spatial derivative of clamped field, equality of an arbitrary padded reference flow with frozen global extension, joint C³ score, joint C¹ characteristic map, derivative in initial velocity of phase bounded by $e^{K(r-s)}$ and derivative of position bounded by $(r-s)e^{K(r-s)}$. No strengthened data/flow hypotheses. All six helpers standard axioms. The public A05 statement is not yet closed.

## 2026-12-23 — dot W1: A05 middle kernel infrastructure

`Likelihood/Outer/MiddleKernel.lean`: smooth physical middle force, support of both force and its derivative in the middle shell, genuine $O(r^{-3})$ derivative coefficient, absolute mark rows $O(\tau)$ for force and $O(\log(2N))$ for derivative. The latter is obtained directly by applying the radial integration formula at power $3-1/\log(2N)$ and exploiting $R\ge N^{-1}$, avoiding an additional shell summation. All checked without external open lemmas. Pinned `lake build RepulsiveChaos.Likelihood.Outer`: 6824 jobs successful. The four principal middle-kernel helpers have standard axioms, and no sorry in either new file. A05 is still OPEN: next are the derivative-under-the-integral and two-way row bounds for the centered primitive and the actual-path chain rule. A06–A08 remain open; latest orders c00aa40 accepted A04 and assign Final/Main after Outer.

## 2026-12-23 — dot P: finite-dimensional convex X4/X5, four of seven

Chief c00aa40 reassigns the seven finite-dimensional lemmas to P before further Pressure. In `Infra/Convex/FiniteDim.lean` the following **exact frozen statement proofs** are checked with no OPEN dependencies:
- `mixed_plane_minors_proof`
- `rankOne_sine_proof` (norm-residual Cauchy–Schwarz, including collinear cases; maximizing vector v)
- `trace_det_amgm_proof` (CFC positive square root and spectral AM–GM)
- `determinant_superadditive_proof` (PD sum inverse trace, epsilon regularization for singular sum, root power inequality).

W2: connect these names when moving definitions unchanged to `Infra/Convex/Defs.lean`; change the import in FiniteDim from Convex to Defs at that integration, keeping the Mathlib imports. Per chief I have not edited the shared interface. The next three are cube determinant, transverse tensor, and translated grid mass.
Pinned `lake build RepulsiveChaos.Infra.Convex.FiniteDim`: 6588 jobs, success.
```
'RepulsiveChaos.mixed_plane_minors_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_residual_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.rankOne_sine_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_pairTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.trace_det_amgm_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_detRoot_add_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_detRoot_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.determinant_superadditive_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2026-12-23 — dot P: all seven finite-dimensional X4/X5 statements proved

The remaining three exact proofs are in `Infra/Convex/FiniteDim.lean`:
- `cube_det_identity_proof`: ordered-pair variance via full double sum, reindex into 1 + d block form, exact positive scalar Schur complement, arbitrary d and m≥1.
- `transverse_tensor_bound_proof`: actual orthonormal eigenbasis of the velocity covariance tensor, conjugation invariance of both traces and the mixed trace; six coordinate terms estimated by two Cauchy–Schwarz inequalities.
- `grid_translation_mass_proof`: explicit intervals of good 1D offsets based on flooring the minimum and maximum; total length ≥3R/4, regardless of the number of labels, product volume gives ≥27R³/64≥R³/4. No assumptions about positioning of origin or grid endpoints.

Together with previous checkpoint, **all seven proofs closed with standard axioms**. W2 should connect the seven names (suffix `_proof`) after changing the import of FiniteDim from Convex to Defs (keep all mathlib imports), in the same integration of the shared interface. I have not changed Convex.lean. Next resume D8 action estimate and D9–D13 according to chief.
Pinned `lake build RepulsiveChaos.Infra.Convex.FiniteDim` succeeded (6598 jobs), all 26 independent declaration axiom checks:
```
'RepulsiveChaos.mixed_plane_minors_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_residual_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.rankOne_sine_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_pairTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.trace_det_amgm_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_detRoot_add_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_detRoot_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.determinant_superadditive_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_pair_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_pair_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_spaceTime_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cube_det_identity_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_outer_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_outer_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_outer_conjugate_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_residual_coord_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_coord_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_sqrt_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_transverse_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.transverse_tensor_bound_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_grid_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.finiteDim_coord_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.grid_translation_mass_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2026-12-23 — dot P: D8 projected stress facts fully CLOSED; D9 cube identity CLOSED

`Stress/Pressure/{Convolution,Assemble}.lean` specialize the checked compact Fubini to kinetic paths and product time × chord parameter; all individual integrals justified, all finite sums interchanged, change of variables on actual Lebesgue time-space. The action equality is the normalized spatial-kernel average of actions at translated admissible test functions, bounded by the single frame supremum. No absolute position cutoff or global velocity regularity used. The frozen `projected_stress_facts` now references these proofs plus the already checked PSD, entry measurability and integrability. The chief's connected X5 proof also closes `cube_matrix_identity`. Only `determinant_integrability` (W2) remains as the transitive OPEN input of `projected_determinant_bound`. Building against merged main afd8bd1.
Pinned `lake build RepulsiveChaos.Stress.Pressure`: successful (6708 jobs). Exact transitive axiom output, 38 declarations, 37 standard and one (projected_determinant_bound) still transitively OPEN:
```
'RepulsiveChaos.pressure_shift_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_original_product_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_hessian_entry_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_hessian_entry_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_trace_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_time_space_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frameZ_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_chord_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_action_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureK' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureChordWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureK_params_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP_params_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureK_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureK_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_translated_product_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureK_translated_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP_product_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP_slice_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP_time_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP_time_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_translated_chord_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureP_translated_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spaceTime_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_spaceTime_space' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_raw_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_trace_on_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureK_y_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_raw_y_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_action_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_convolution_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_stress_action_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_stress_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cube_matrix_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_determinant_bound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RepulsiveChaos.action_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
```
## 2026-12-24 — dot W1: A05 differentiation, visit estimate, and finite chain algebra

The following proof files are finished and pinned-build verified after merging
main at `3580e28`:

- `Outer/VisitRows.lean`: weighted inverse-cube visit integral bounded by
  `4*V/R^2`; dyadic shell summation with the support interval.
- `Outer/RawGradient.lean`: genuine initial-velocity derivative of the
  co-moving raw score, including the extra elapsed-time factor on the spatial
  derivative of the force.
- `Outer/CentreGradient.lean`: differentiate the two-mark centering under
  the integral, zero mean in the fresh mark, both absolute rows.
- `Outer/RawPrimitive.lean`: joint continuity and measurable compact time
  integral, differentiation under that integral.
- `Outer/CentreAverage.lean`: exact map/centering/Fubini identity reducing
  the moving-measure primitive to the raw primitive centered at the base time.
- `Outer/RawRows.lean`: both instantaneous absolute mark rows and time/mark
  Fubini bound.
- `Outer/Defs.lean`: unchanged definitions moved from the interface.
- `Outer/ChainAlgebra.lean`: exact force row sum, upper-to-ordered pair
  rearrangement, and assembly of the full chain correction from the individual
  pair differential identity.

Pinned `lake build RepulsiveChaos.Likelihood.Outer`: 6846 jobs, success.
All 23 new helpers below have precisely the standard axioms
`[propext, Classical.choice, Quot.sound]`:
- `outer_inverseCube_visit`
- `outer_score_spatial_bounds`
- `outer_fderiv_inner_le`
- `outer_raw_velocity_bound`
- `outer_raw_integrand_C1_on`
- `outer_centerKernel_velocity`
- `outer_centerKernel_derivative_rows`
- `outer_weight_continuous`
- `outer_interval_parameter_measurable`
- `outer_rawPrimitive_deriv`
- `outer_centerKernel_const_mul`
- `outer_centerKernel_map`
- `outer_centerKernel_integral`
- `outer_primitive_center_eq`
- `outer_fderiv_odd`
- `outer_integral_row`
- `outer_weightVel_bound`
- `outer_transport_integral`
- `outer_weightVel_rows`
- `outer_forceRow_sum`
- `outer_ordered_sum`
- `outer_chain_correction`
- `outer_actual_chain_assemble`

A05 public `middleGrad_bounds` and `middle_primitive_chain` remain OPEN.
The first is reduced to combining the verified visit integral with the
pointwise raw derivative and two centered row bounds; the second now only
needs the differential identity for an individual pair along actual
particle paths. Their original statements and the remaining A06–A08
statements are unchanged; no new sorry added.

## 2026-12-23 — dot P: D9 cube pressure reduction completely checked

`Stress/Pressure/{CubeMeasure,CubeBound}.lean`: exact ball Haar scaling, kernel lower bound, projected cube corner and chord geometry, weight lower bounds, disjoint ordered pair/label cube partition at every time even with overlapping projected balls, PSD domination, superadditive determinant, integrate each ball and take the supremum over finite cube families (so no hidden truncation in Q), joint frame action sum and power bound, time-space Tonelli. The constant is the maximum of the reciprocals of the two positive dimension-specific factors times the X4 constant, giving the exact frozen R·J^(1+1/d) estimate. The original theorem `cube_pressure_bound` references the fully checked `pressure_cube_bound_of_input` with `projected_determinant_bound` as input. Only W2's `determinant_integrability` remains transitively OPEN; no extra hypotheses in the frozen statement, no new sorry. D10–D12 and D13 next.
Pinned `lake build RepulsiveChaos.Stress.Pressure`: 6790 jobs, successful. Axiom checks: 42 new declarations standard, two public statements transitively OPEN:
```
'RepulsiveChaos.pressure_PSD_det_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_det_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_det_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_det_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeMatrix_PSD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureBallMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureBallMass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_volume_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_kernel_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_projection_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_projection_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCubeCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_corner_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCubeCenter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_spatial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_norm_chord_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_chord_spatial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_velocityWeight_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_velocity_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCubeCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCubeCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_kinetic_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_pressure_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_psd_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressurePairCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressurePairCoeff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_sum_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_det_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCubeFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCubeFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureCubeFactor_scaling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_det_finite_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_det_tsum_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_projected_det_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_det_lintegral_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_frame_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_frame_power_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_bound_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cube_pressure_bound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RepulsiveChaos.projected_determinant_bound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```
### Follow-up: A05 raw time bound checked

`Outer/A05Bounds.lean` closes the genuine raw velocity derivative bound
`outer_weightVel_time_bound`, with uniform scale $O(\tau/R^2)$.
Seven standard-axiom-only helpers: `outer_middle_caps`,
`outer_weight_visit`, `outer_middle_weight_major`, `outer_time_major_arith`,
`outer_time_integral_major`, `outer_weightVel_time_generic`,
`outer_weightVel_time_bound`. The scalar visit estimate is integrated
before taking the supremum; the upper-radius visit bound is extended by
the trivial interval length. Pinned Outer build successful (6848 jobs).
The centered public estimate is still being assembled; no frozen
statement was edited.

## 2026-12-24 — dot P: D12 plane reduction and cube determinant measurability

`Stress/Pressure/GridMeas.lean` gives measurable cube membership using time clamping and floor intervals, measurable entries after finite sums, and a.e. determinant pressure on the actual time slab. `Plane.lean`: exact Schur identity, PSD pure minors, three plane mixed-term identity and square-root estimate; full two countable sums and time integrals then reduce the frozen `cube_plane_bound` to three applications of `cube_pressure_bound`. The reduction itself is closed. The public plane bound is still transitively OPEN only through determinant_integrability (W2). Next D10/D11 grid translation averaging and shell estimates. 
Pinned `lake build RepulsiveChaos.Stress.Pressure` successful (6794 jobs); all 12 new declarations standard axioms, public plane bound transitive OPEN:
```
'RepulsiveChaos.pressureClamp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureClamp_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureClamp_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureClamp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeLabel_clamp_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeMatrix_clamp_entry_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_det_aemeasurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressurePlane' depends on axioms: [propext]
'RepulsiveChaos.pressure_projectMatrix_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_plane_minor_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_three_planes_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_plane_bound_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.cube_plane_bound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

## 2026-12-24 — dot P: D10 grid-averaged scaled kinetic close-pair estimate

`Stress/Pressure/{GridJoint,Line}.lean` gives joint time × offset measurability (clamp only outside sampled time), 1D cube determinant identity, velocity-bin integer floor choice, generic finite-to-countable selection counting, translated-grid box mass and pair-offset mass via X5, Tonelli and exact R³ cancellation. Fully checked `pressure_scaled_close_bound` is the desired kinetic estimate in scaled coordinates, conditional only on the cube pressure input at radius 4u, with constant 48C. No truncation of unbounded bins. Next change variables to physical slow/fast estimates, dyadic unweighted fast count and D11 triple counting. All 27 new declarations use only standard axioms.
Pinned `lake build RepulsiveChaos.Stress.Pressure` successful (6798 jobs).
```
'RepulsiveChaos.pressure_cubeLabel_joint_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeMatrix_joint_entry_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_det_joint_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cube_det_product_aemeasurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureAxis' depends on axioms: [propext]
'RepulsiveChaos.pressure_line_cube_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_line_cube_lower_vel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_line_cube_lower_force' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureRound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureRound_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureRound_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureRound_pair_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_select_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_line_weighted_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureGridBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureGridBox_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureGridBox_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_cubeIndex_offset_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_sameCube_meas' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_sameCube_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_grid_pair_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_line_grid_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_line_grid_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureAxisWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureAxisWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressureAxisWeight_aemeasurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaled_close_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2026-12-24 — dot P: physical-time slow/fast kinetic close-pair reductions

`Stress/Pressure/PhysicalLine.lean` proves H=1 admissible, exact Lebesgue interval rescaling, scaled relative norm, physical close-pair density integrability, H·integral close bound and the shell H/2<|w|≤H bound with constant 96C. This supplies the first two clauses of D10 via the frozen cube pressure interface; still need the dyadic fast μ² count and final wrapper. All eight declarations checked standard axioms; no transitive OPEN assumptions except explicit input on the cube bound, which is supplied by D9 in the wrapper.
Pinned `lake build RepulsiveChaos.Stress.Pressure` successful (6800 jobs).
```
'RepulsiveChaos.pressure_speed_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_integral_rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_scaledW_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressurePhysicalDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_physicalDensity_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_physicalDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_line_physical_close' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.pressure_line_fast_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2026-12-24 — dot W1: A05 centered middle-gradient bounds closed

`Likelihood/Outer/GradBounds.lean` proves the exact frozen
`middleGrad_bounds_proof`, connected to `middleGrad_bounds` in the public
interface. The visit-weighted time derivative estimate is combined with
the two instantaneous mark-row bounds, reference transport and centering.
The uniform bound and both absolute rows have the stated powers (log
exponent one), and the derivative is exactly the middle primitive's
velocity gradient with the fresh-mark mean zero. No statement changed.

Pinned `lake build RepulsiveChaos.Likelihood.Outer`: 6850 jobs, success.
`#print axioms` confirms standard axioms only
`[propext, Classical.choice, Quot.sound]` for `middleGrad_bounds`,
`middleGrad_bounds_proof`, `outer_avgTau_eventually` and
`outer_logScale_one_le`. The remaining A05 actual-pair identity (and
therefore `middle_primitive_chain`) is next; then A06–A08.

## 2026-12-24 — dot W1: A05 fully closed

`middle_primitive_chain` is now the exact frozen statement proved by
`Outer/ChainProof.lean`. Pulling the actual marks back to the reference
flow with base time t gives derivative (0, actual force minus E).
In these fixed-base variables the primitive is exactly the centered
triangular time average of the transported raw score under the fixed
law at t. The mark derivative is continuous and bounded on a clamped
padded window; dominated integration proves its existence through
centering. The time partial derivative uses the translated interval
identity (no time derivative bound on the score). The continuous
partial derivatives combine, and symmetry gives the two velocity
gradients. The finite pair-sum assembly is the previously checked one.

Pinned `lake build RepulsiveChaos.Likelihood.Outer`: success, 6862 jobs.
`#print axioms`: all thirteen declarations below depend precisely on
`[propext, Classical.choice, Quot.sound]`.
- `middle_primitive_chain`
- `outer_chain_joint`
- `outer_pair_integral`
- `outer_pair_keep_first_apply`
- `outer_pair_keep_second_apply`
- `outer_pair_center`
- `outer_pair_raw_bound`
- `outer_base_raw_C1`
- `outer_base_raw_continuous`
- `outer_roll_diff`
- `outer_base_path_deriv`
- `outer_pair_gradient_eval`
- `middle_primitive_chain_proof`

A05 has no remaining open input. A06–A08 remain open; next is A06:
small-separation signed row and repeated-source bound.

### 2026-12-24 — P: D10 complete modulo the inherited determinant input

Rebuilt the pinned Lean 4.37.0 / Mathlib cache after the cloud workspace was reprovisioned, from main 9a2d6d2. `Stress/Pressure/Dyadic.lean` proves the finite dyadic selection and geometric sum, the relative speed cap and selected speed scale, and lossless integration of bounded measurable pair kernels on the compact prefix. `Stress/Pressure/FastCount.lean` proves the unweighted fast count by finite dyadic velocity shells with weights 2^-j (discarding inadmissible scales), and the μ² bound by a second finite dyadic radius sum. The two truncation lengths disappear from the bounds; the transition region of μ is covered by μ≤1, and μ=1/r for r≥2. `stress_line_fast` in `Stress/Pressure.lean` now has its original statement proved, all three clauses, with a common constant 768 times the cube-pressure constant. No new sorry or axiom. 
Checks: `lake build RepulsiveChaos.Stress.Pressure` completed successfully (6826 jobs); `lake env lean /tmp/D10Axioms.lean` printed [propext, Classical.choice, Quot.sound] for all 17 new helpers/definitions (`pressure_dyadic_select`, `pressure_dyadic_cap`, `pressure_geo_sum`, `pressure_rel_speed_cap`, `pressure_selected_speedScale`, `pressurePairSum`, `pressure_pairSum_integrable`, `pressureFastShell`, `pressureFastCount`, `pressure_fastShell_integrable`, `pressure_fastCount_integrable`, `pressure_fastCount_bound`, `pressure_mu_large`, `pressure_mu_dyadic`, `pressureFastMu`, `pressure_fastMu_integrable`, `pressure_fastMu_bound`). The public `stress_line_fast` has [propext, sorryAx, Classical.choice, Quot.sound], inherited only through `cube_pressure_bound` / `determinant_integrability` (W2). Next D11 mixed triple count, D12 budgets, D13 continuation; per latest orders no convex takeover.
## 2026-12-24 — dot W1: A06 supporting estimates

Checked (standard axioms only) reusable A06/A07 infrastructure:
- `Outer/RowTests.lean`: uniform nonnegative and vector signed row
  Bernstein good sets, conditional on the centre, union bound over
  all rows. The signed variance uses the product of sup cap and
  absolute row integral.
- `Outer/PairTest.lean`: exact disjoint-tuple application to ordered
  distinct pairs; each label's incident sum is the sum of its row and
  column. Expected sum is bounded by N² times the row mean.
- `Outer/NearForce.lean`: physical core bounded by the uncut Coulomb
  norm; uniform absolute row, near row O(y), symmetric force-row
  envelope with cap O(M), and far cap O(q/τ²). The close integral
  uses an enclosing ball of radius 2y.
- `Outer/NearAlgebra.lean`: take the signed g row before absolute
  values, and split the repeated-source term at τ; exact deterministic
  bound Gsigned*Dnear + Gabs*Dmid + Dfar*N*grow.
- `Outer/NearScales.lean`: explicit power gaps for all terms of that
  deterministic bound, including p²M≤Ny, p q τ≤τ²R², Ny=1/ε, and
  the square-root term and remaining terms gaining N^(-δ/4).

All 13 new theorem declarations have standard axioms only:
- `outer_row_good_nonneg`
- `outer_row_good_signed`
- `outer_pair_total_test`
- `outer_core_le_coulomb`
- `outer_core_abs_row`
- `outer_core_near_row`
- `outer_forceEnvelope_symm`
- `outer_forceRow_le_envelope`
- `outer_forceEnvelope_caps`
- `outer_forceEnvelope_row`
- `outer_forceEnvelope_near_row`
- `outer_near_repeated_algebra`
- `outer_a06_scales`

A06 public statement is still OPEN: combine these good sets, their
confidence allocation and the fixed logarithmic factors with A05's
concrete g bounds; no strengthened hypotheses or changed statements.
A07 and A08 follow.

### A06 confidence and final scalar arithmetic

`Outer/NearConfidence.lean`: `outer_log_absorb_constant` absorbs fixed
constants/logarithms with half of any prescribed power, and
`outer_near_confidence` gives the exact budget for eight N-weighted
Bernstein events and two disjoint tuple tests, at s=(a+3)p and n=ceil s.
`Outer/NearNumerical.lean`: `outer_a06_numerical` combines the
signed and absolute g-row Bernstein thresholds, force and near-pair
thresholds, obtaining the strict N^(-δ/4) power before absorbing the log.
All three have the three standard axioms only. It remains to instantiate
the five good sets at each reference time and apply the deterministic
algebra, then A06 will be closed.

### 2026-12-24 — P: D11 mixed line estimate complete modulo determinant input

`Pressure/{MixCore,MixGrid,MixActual}.lean` and the unchanged statement of `stress_line_mix` in `Pressure.lean`. A shell edge has stress ≥ u F(u)/4 (including radii straddling the cutoff). Trace of the force matrix is exactly the unordered edge stress sum, and the ordered sum is twice this; multiplying by cube cardinality allows the second neighbor to repeat the first. The translated-grid mass for all three labels is ≥ R³/4 with R=8u; the anchor's velocity bin contains both slow neighbors. Full countable sums are interchanged by Tonelli, with measurable joint cube determinants, then the actual triple indicator is converted to the frozen product of counts. Constant 768 times the cube-pressure constant. No stronger hypothesis or changed statement.
`lake build RepulsiveChaos.Stress.Pressure`: successful (6832 jobs). `lake env lean /tmp/D11Axioms.lean`: all 21 new helpers/definitions have [propext, Classical.choice, Quot.sound]; public theorem `stress_line_mix` inherits [propext, sorryAx, Classical.choice, Quot.sound] only from `determinant_integrability`. Exact names: pressure_force_shell_lower, pressure_relR_symm, pressure_scaledStress_symm, pressure_scaledN_unit, pressure_trace_force, pressure_ordered_pair_sum, pressure_triple_cube_bound, pressureRound_triple_labels, pressure_triple_pointwise, pressure_sameTriple_mass, pressure_grid_triple_integral, pressure_triple_grid_slice, pressure_triple_grid_time, pressureMixWeight, pressure_mixWeight_nonneg/cube/geom/sum/aemeasurable/integrable, pressure_mix_actual. Next D12 budgets and D13 continuation.

### 2026-12-24 — P: D12 partial, W budget closed given D10; transverse cube estimate

On main d3955ce. New independent `Pressure/BudgetScalars.lean` and `Pressure/BudgetW.lean` prove `pressure_budgetW_of_line` from exactly the slow and fast clauses of D10 with line constant K: W ≤ 4(4+2D) logScale(N) λ K. This uses a finite dyadic radius majorant with geometric weights, then a dyadic speed cap at most (3+2D) logScale(N); no minimum separation, no unbounded speed assumption. Also proves F≤4λμ² (including transition), F≤λ, and the logarithmic cap. `Pressure/TransverseCore.lean` applies the checked finite-dimensional tensor inequality to precisely the unordered cube edges (including empty cube), yielding `pressure_transverse_cube` and the physical H=1 transverse velocity identity. No edits to the public statements yet.
Checked `lake build RepulsiveChaos.Stress.Pressure.BudgetW` (6834 jobs) and `lake build RepulsiveChaos.Stress.Pressure.TransverseCore` (6824 jobs), both success. `/tmp/BudgetWAxioms.lean` and `/tmp/TransCoreAxioms.lean` print [propext, Classical.choice, Quot.sound] for all 25 added declarations, including the two final helper theorems. Next transverse grid average and geometric radii, B by row Cauchy-Schwarz and short shell grouping. D12 and D13 still open; no new sorry.

### 2026-12-24 — P: D12 partial, T budget closed given cube pressure

`Pressure/{TransverseGrid,TransverseActual,BudgetTScalars,BudgetT}.lean`: the transverse cube inequality gives a weighted pair bound by the three coordinate-plane pressures, then offset/time integration with jointly measurable cube determinants bounds each slow transverse shell by 144 C u J^(3/2). The actual shell is integrable (clamped measurability and finite nonnegative integral). Force-shell ratio F(r) ≤ 3 sqrt(F(u)/u) sqrt(rF(r)); geometric radius scales u=2^(j+1) and u=2^-j cover every r>0, and sqrt(u F(u))≤sqrt(λ)(3/4)^j in both families. Tonelli gives `pressure_budgetT_of_cube`: T≤3456 C sqrt(λ) J^(3/2), with no minimum-separation restriction. `lake build RepulsiveChaos.Stress.Pressure.BudgetT` passed; `lake env lean /tmp/BudgetTAxioms.lean` printed only [propext, Classical.choice, Quot.sound] for all 22 added declarations, including the final helper. W and T are thus checked independently from their upstream inputs. Remaining D12 B, then combine the three inequalities with D3a and close D13.
## 2026-12-24 — dot W1: A06 closed

`Outer/NearProof.lean` now assembles all five good sets, the exact
signed-row and repeated-source deterministic bound, and the confidence
and logarithmic absorption estimates, with gain exponent δ/8. The
public `middle_near_repeated_test` is connected, frozen statement
unchanged. Pinned Outer build 6882 jobs successful. Both
`middle_near_repeated_test` and `middle_near_repeated_test_proof`
depend exactly on [propext, Classical.choice, Quot.sound].
Next A07, distinct triple sum on r>s².

## 2026-12-24 — dot W1: A07 supporting estimates

Nine proof files for the distinct-triple argument are checked:
`DistinctForce` (truncated-force cap, square row and bias);
`DistinctRows` (fixed-subset signed variance/nonnegative Bernstein);
`DistinctGram` (Gram kernel, conditional variance and size);
`DistinctScales`, `DistinctNumerical` (source/Gram thresholds,
strict variance and cap gaps, confidence with polynomial colour loss);
`DistinctColour`, `DistinctAlgebra` (colour law and exact factor 8,
exceptional fraction and fixed-colour sum); `DistinctFibre` (fiber
conditional test and measurable source/column conditions);
`DistinctSource` (source good-event union bound). All 29 audited
theorems use only standard axioms. The public A07 statement is OPEN;
the centered truncated-force row combination and final assembly are next.
- `outer_subset_row_good_nonneg`
- `outer_subset_row_good_signed`
- `outer_subset_row_good_variance`
- `outer_gram_bounds`
- `outer_xi_bounds`
- `outer_xi_variance`
- `outer_truncated_caps`
- `outer_truncated_square_row`
- `outer_truncated_bias`
- `outer_a07_scales`
- `outerColourLaw_pattern`
- `outerColourLaw_real_triple`
- `outer_colour_fibre_bound`
- `outer_colour_bad_measure`
- `outer_colour_expectation`
- `outer_colour_average_bound`
- `outer_distinct_zero`
- `outer_colourSum_eq_fibre`
- `outer_delta_mix`
- `outer_gram_source_mix`
- `outer_colour_cap`
- `outer_sourceGood_measurable`
- `outer_columnGood_measurable`
- `outer_sourceGood_mix`
- `outer_colourSum_measurable`
- `outer_distinct_fibre_tail`
- `outer_a07_numerical`
- `outer_distinct_confidence`
- `outer_source_bad_bound`
### 2026-12-24 — P: D12 complete (conditional only on D3a and determinant integrability)

From main d9c85a5. `Pressure/{BudgetRows,BudgetBScalars,BudgetBRows,BudgetBMajorants,BudgetBRestricted,BudgetBNear,BudgetBDecompose,BudgetB}.lean` prove the B budget without strengthening any frozen premise. Bounded, measurable rows on the actual prefix; positive-parameter integrated Cauchy and finite-sum row energy estimate; shell energy from D11; ordered fast μ row via twice the unordered sum and finite Cauchy; slow force majorant via the geometric small/far shell sum; slow far μ majorant via logarithmically many dyadic radii; near μ/covered-force product grouped by maximum of the two radii using the D11 shell times close row including repeated neighbors. Tiny force row cost bounded by one with exponent E=4D/(1−σ)+D, finite cutoff 2^−m with m≤(3+2E)logScale(N); all fast forces cost ≤8 kλ K. Uniform B constant explicitly recorded. The frozen `stress_three_budgets` now proved using D3a to supply J finite and J≥k, D10–D11, and the W and T helper bounds from the accepted checkpoints.
`lake build RepulsiveChaos.Stress.Pressure` successful (6874 jobs); `lake env lean /tmp/BudgetBAxioms.lean` exit 0, 89 new helpers/definitions all [propext, Classical.choice, Quot.sound]. The public `stress_three_budgets` has [propext, sorryAx, Classical.choice, Quot.sound] inherited from `stress_action_bound` and `determinant_integrability`; no new sorry. Local maxHeartbeats 800000 only in `pressure_budgetB_of_inputs`. Next D13.

### A07 centered far-row bound

`DistinctCenter.lean`: `outer_truncatedRow_eq` and
`outer_truncated_center_bounds` checked, standard axioms only.
The centered truncated force row has mean zero, cap O(q/y²),
variance O(q²/y), and the discarded mean is O(qy). This uses
the existing core bias bound, truncated spatial absolute/squared
rows, and the y³ spatial mass bound for the bias correction.
Only the final good-colour/conditional-test assembly remains.

## 2026-12-24 — dot W1: A07 fully closed

`DistinctNumerical.lean`: two additional standard-axiom helpers
`outer_a07_cap` and `outer_log_absorb_cap` bound the deterministic
colour sum by N⁵. `DistinctProof.lean` proves exactly the frozen
`middle_distinct_test` via the fixed-source force and Gram good sets,
fresh-mark column bound, conditional signed test, exceptional colour
fraction N⁻¹⁰, and the exact colour average identity. The gain is
half of the minimum of the positive conditional-test gain and one.
Pinned Outer build 6906 jobs, successful, standard axioms only for both
`middle_distinct_test` and `middle_distinct_test_proof`.

A08 has begun: `ExteriorAlgebra.lean` proves
`outer_triple_split_bound`, the deterministic split of the triple
correction into the two estimated A06 pieces and the A07 piece.
Standard axioms only. Next transfer the jointly measurable fixed-time
bad sets, integrate the exact chain and handle the outermost likelihood
slices.
`ExteriorIntegralTools.lean`: `outer_integral_exception` is checked
(standard axioms), giving a bound on the time integral from a good
pointwise envelope and the exceptional length times a global cap.
### 2026-12-24 — P: D13 complete; pressure chain D8–D13 connected

Merged main f58a680 before D13. New `Stress/Pressure/Continuation.lean`: asymptotic smallness (log/power and strictly positive Δ/2−δ′), real action bound from D3a, normalisation of both nonlinear budgets by k(kλ)^(1/2) with kλ≤N^-Δ, exclusion of exact 2k contact, and continuous IVT argument. `stress_continuation` now proved with the frozen statement, using D2 continuity and initial budget, D3a finiteness and action estimate, and D12 plus the given prefixInput. `lake build RepulsiveChaos.Stress.Pressure` succeeded (6878 jobs). `lake env lean /tmp/ContinuationAxioms.lean` exit 0: pressure_contact_smallness, pressure_action_real_le, pressure_contact_nonlinear, pressure_contact_excluded and pressure_no_contact all have [propext, Classical.choice, Quot.sound]. Public stress_continuation and stress_three_budgets have [propext, sorryAx, Classical.choice, Quot.sound], only inherited from the existing D2/D3a/determinant-integrability inputs as applicable. No new placeholder. Pressure D8–D13 is connected; next per ORDERS I take FAST-PROOFS metric chain M1–M4 in Fast/Metric/*.lean (existing AC calculus reused, no edits to the other writers' Fast files).

### 2026-12-24 — P: FAST-PROOFS M1.1–M1.5 verified

Started assigned Fast metric chain. Read FAST-PROOFS.md and the paired Lean blueprint. Moved all 13 definitions of `Fast/Metric.lean` verbatim to `Fast/Metric/Defs.lean`; all four frozen theorem statements compared textually unchanged. `Fast/Metric/Support.lean` proves supportingCost_spec, supportingCost_convex_lipschitz, supportGap_facts (exact blueprint signatures, arbitrary center). `Fast/Metric/Softmax.lean` proves positive and integrable weight normalisers, finite ξ-density measure on the closed unit ball, equivalent weighted integral and full C∞ smoothness by Mathlib's parametric integral lemma (no derivative of the nonsmooth supporting cost needed). Exact M1.4 and M1.5 signatures. `lake build RepulsiveChaos.Fast.Metric` success (6888 jobs); `lake env lean /tmp/FastM1Axioms.lean` exit 0, 31 declarations (13 moved definitions and 18 new declarations) all standard axioms. No new sorry. Next M1.6 differentiation under the integral and covariance, M1.7 convexity and gradient/Hessian bound to close softmax_test_facts. Other Fast owners untouched.

### 2026-12-24 — P: FAST-PROOFS M1 closed, standard axioms

New `Fast/Metric/{Derivatives,VarianceBounds,Admissible}.lean` prove exact blueprint M1.6 and M1.7: smooth moments in the fixed ξ-density measure differentiated under the integral on affine lines, quotient rule yields gradient and covariance Hessian, variance via nonnegative centered square and moment bounded by ‖h‖²; gradient norm ≤1 by directional mean, convexity on each affine segment by scalar second derivative ≥0. Hessian symmetry is reduced to Mathlib symmetric second Fréchet derivative and the operator norm bound follows from polarization and the positive quadratic form. Frozen `softmax_test_facts` now proved from M1.1–M1.7, with standard axioms. `lake build RepulsiveChaos.Fast.Metric` successful (6894 jobs); `lake env lean /tmp/M1CompleteAxioms.lean` exit 0, all 17 new helpers/definitions and the final theorem have [propext, Classical.choice, Quot.sound]. No extra hypothesis, no new placeholder. Next M2 variance lower bound, M3 metric AC, M4 marked metric bound.

### 2026-12-24 — P: FAST-PROOFS M2 complete, standard axioms

M1 accepted by Team A on main 21a1b24. New `Fast/Metric/{LevelSet,Mass,Clusters,Probability,VarianceLower,Energy}.lean` proves all six M2 statements with exact blueprint signatures. Level sets convex/compact, positive volume via homothety of the whole unit ball towards a support slope, level dilation using exact Haar homothety volume. Softmax normalizer mass bound via nonnegative countable series exp(1−j) j^d (j=0 discarded), measurable level indicators, Tonelli and summability. The exact two-cluster variance estimate is proved without product measure by clipped distances to the two half-lines and the algebraic identity (p+q)(pA²+qB²)−pq(A+B)²=(pA−qB)². Normalized density is a proved probability measure, its variance equals the original softmax covariance; the two quarter-homotheties about actual extrema have the prescribed volume and gap separation. The dyadic scale selection and sum lower bound prove `energy_ge_slope_gap`. `lake build RepulsiveChaos.Fast.Metric` successful (6906 jobs); `lake env lean /tmp/M2Axioms.lean` exit 0, all 33 new declarations [propext, Classical.choice, Quot.sound]. No global hypotheses or new placeholders. Next M3 (AC gap metric) and M4.

## 2026-12-24 — W1: A08 fully closed (I:out)

Merged main d35ecf0 and reread ORDERS. The frozen theorem `exterior_integral` is closed, with its leading constant independent of the stopping barrier B. The proof is in ExteriorProof and the connected Exterior* modules. A03/A06/A07 enter a single measurable fixed-time bad set for the primitive, running average, and total triple correction. The gradient's joint Borel measurability follows from parameter-dependent fderiv of the jointly continuous clamped primitive, not from choosing fixed-time good sets. The endpoint estimate uses the good initial grid node and a backwards interval of twice the exceptional length, by the derivative cap and mean-value theorem; its exceptional length is transferred by F5. The outermost slices use confidence l+4 at likelihood floor l, pointwise density transfer, a finite union and Fubini/Markov, so the outer bound is C(4p+4 Lambda_+) independent of B. Both integral errors use exponential absorption of a uniform N^6 cap; the exact exterior kernel splitting and integrability are proved. A08 and all 40 Exterior* declarations were checked with #print axioms, solely [propext, Classical.choice, Quot.sound] (41 declarations including the public theorem). `lake build RepulsiveChaos.Likelihood.Outer` succeeded, 6932 jobs. No sorry in Outer or any of these new files. The final proof and its dependencies are committed together to keep the checked wrapper complete. Next: STRESS-REST part A then part B, as ordered.
### 2026-12-24 — P: FAST-PROOFS M3 complete, standard axioms

M2 accepted; latest main d35ecf0 also closes W2's determinant interface. Exact frozen `convex_gap_metric` is now proved in `Fast/Metric.lean`, from `Fast/Metric/{GapCurve,ACMetric}.lean`: `convex_comp_hasDerivAt`, `curve_ae_differentiable`, `gapMetric_deriv_bound`, `gapMetric_ac`, `metric_ennreal_half_sq`, `ac_sq_increment`. Convex composition differentiability yields the same supporting slope derivative at the good times, simultaneously for every slope; M2 supplies the pointwise square bound. For the integrated increment, AC fundamental theorem and ENNReal Hölder handle even potentially non-integrable metric energy, with no extra hypothesis. The only necessary blueprint interface correction: M3.4 `gapMetric_ac` needs `0 ≤ T` (already a hypothesis of the frozen F6 theorem), because its ball membership is on ordered `Icc 0 T` and absolute continuity is on the unordered interval. No frozen theorem altered. Initial `lake build RepulsiveChaos.Fast.Metric` succeeded (6912 jobs), and `lake env lean /tmp/M3Axioms.lean` exited 0 with standard [propext, Classical.choice, Quot.sound] for all seven declarations.
Next M4 marked metric estimate. Please clarify ownership of remaining `trim_frame_budget` and `weighted_triple_tensor`: the latest order mentions them alongside M3/M4, but M5 remains explicitly assigned to W2 (Fast/Count) and P5 was in Team A's allocation. I will avoid simultaneous modifications while establishing the marked estimate.

Rebuilt against accepted main d35ecf0: same target (6918 jobs) and the exact seven axiom checks passed again.

### 2026-12-24 — P: FAST-PROOFS M4 closed, standard axioms

M3 accepted by Team A at main f950746; final allocation P = M4, then P3–P5, W2 = M5/P1/P2, noted. Frozen `marked_metric_bound` now proved without alteration. New `Fast/Metric/{MarkedBall,MarkedAlgebra,MarkedDegenerate,MarkedDensity,MarkedIntegral}.lean` contain exact M4.1–M4.9 signatures. The frame ball uses initial mean via average of all cross-time differences, with position increments estimated from pos_ode; no absolute position bound. Scale count is explicit logarithmic bound. Marked identity and sum use exact quadratic homogeneity and unordered-pair symmetry, including zero distances and diagonal, chord flip, and both endpoint weights by Harnack; pressure charge is to the whole scale-family supremum. M4.8 holds even for arbitrary StressParams as written: if a softmax scale is zero its test is constant, and for zero radius the support costs on unit slopes agree with those of a unit ball and the slope-one cone based at its center. Hence no extra positive-N hypothesis in the blueprint lemma. The nonnegative density integral comparison is with genuine finite action-family integrals (M4.9). `lake build RepulsiveChaos.Fast.Metric` 6946 jobs; rerun at main f950746, same result. `lake env lean /tmp/M4Axioms.lean` 24 declarations, exit 0, all standard [propext, Classical.choice, Quot.sound], repeated after sync. Next P3 (`fast_speed_geometry`), then P4 and P5 in Fast/Impact. No ownership overlap.

### 2026-12-24 — P: P3.1, P3.2 checked; shared definitions import question

`Fast/Impact/{SpeedIntegral,ForceDifference,RelativeForce}.lean` now prove exact P3.1 `scaledW_integral_repr` and P3.2 `relative_internal_accel_le`. Positive (not necessarily dyadic) rescaling of the genuine velocity and acceleration integrals; inverse-cube difference algebra at far sources gives cancellation explicitly (bound 32/(1+r)^3), near sources use the exact uniform cap λ. Split mutual force and common source sums, giving C₀=250. Builds: `lake build RepulsiveChaos.Fast.Impact.SpeedIntegral` 6750 jobs, `lake build RepulsiveChaos.Fast.Impact.RelativeForce` 6952 jobs; `lake env lean /tmp/P3aAxioms.lean` checked all ten declarations/definitions, standard axioms only (no transitive sorry).
**Import layout request**: P3.2 currently imports `Fast/Passages.lean` for `localCountM`; P3.3/4 also need `fastPassage`, `fastExteriorGood`; P4 needs `fastDirection`, `impactParameter`. To later close the theorem bodies in the shared `Fast/Passages.lean` without an import cycle or concurrent changes to W2's declarations, please move the frozen definitions verbatim to a shared `Fast/PassageDefs.lean` (or coordinate with W2 if Count/Defs is already planned). I will keep working in `Fast/Impact/*` in the meantime and replace its imports once this is merged. No edits to shared Passages by me yet.

### STRESS-REST A1 (W1)

Started Part A of STRESS-REST, then Part B, per the chief's revised order. `Stress/Rest/Extension.lean` proves `RepulsiveChaos.StressRest.c1_extension` exactly as in the blueprint. Integrating the continuous clamped derivative gives the tangent-affine extension, and a zero derivative within the closed interval identifies it with the original function, including T=0. Pinned build and #print axioms passed, [propext, Classical.choice, Quot.sound]. Next A2 scaledR_c1_extension, then A3 retained_horizon and A4 excursion_weight_measurable.
### 2026-12-24 — P: P3 fully proved as separate checked interface

`Fast/Impact/{Oscillation,SpeedGeometry}.lean` prove exact P3.3 `fast_osc_bound` and P3.4 `speed_geometry_of_osc`, plus `fast_speed_geometry_checked` with the exact type of frozen `fast_speed_geometry`. The latter is not yet attached to the shared original until the definitions-only split mentioned above. No reliance on a sorry in that file. P3.3 uses genuine integrable scaled accelerations, local-count and exterior norms on the excursion, monotonicity in the integration interval and both goodness budgets. For P3.4 the one-sided depth argument in the blueprint does not give the claimed lower constant; instead we use both endpoints of radius ρ and the interior point of radius <ρ/2. The oscillation guarantees that this point is within 1/8 of its time-linear interpolation of the endpoints. The exact Euclidean chord norm-squared identity gives endpoint separation ≥5/8, hence d‖W‖≥1/2 (stronger than 8/17), while d‖W‖≤17/8 and retained endpoint speed gives d≥1/2 and ‖W‖≤2. No statement change. `lake build RepulsiveChaos.Fast.Impact.Oscillation` 6956 jobs; `lake build RepulsiveChaos.Fast.Impact.SpeedGeometry` 6958 jobs; `lake env lean /tmp/P3bAxioms.lean`, `/tmp/P3cAxioms.lean` exit 0, 13 declarations standard [propext, Classical.choice, Quot.sound]. All four P3 lemmas and the exact wrapper checked. Next P4.
### STRESS-REST A2–A7 (W1)

A2/A3: `Stress/Rest/Radius.lean` proves `scaledR_c1_extension` on the entire prefix (including one-sided boundaries) via the positive norm squared and square-root chain rule, and `retained_horizon`. A4: `Weight.lean` proves exact joint Borel weight measurability by continuous clamped-time vector and frame-weight extensions and parametric integration. A5–A7: `Enumeration.lean` proves `levelBudget_lt_top`, `levelBudget_enum`, `levelBudget_aemeasurable`, `levelBudget_mono` unchanged. The finite enumeration of deep excursions makes A5 unconditional without a quantitative count; nullable endpoint speed cuts are applied to the enumerated indices. All 18 declarations checked by #print axioms: [propext, Classical.choice, Quot.sound]; pinned Enumeration build passed (6718 jobs). Next A8, A9 need the uniform excursion cost/cardinality from W2; A11–A13 proceed independently meanwhile.

### 2026-12-24 — P: P4.1–3 and integrability P4.8 checked

Team A accepted P3 and attached it to `fast_speed_geometry` in main ba70e14; definitions-only split received and synced. New `Fast/Impact/{CrossNorm,Direction}.lean` prove exact `crossNorm_facts`, `sine_triangle`, `fastDirection_regular`, `crossNorm_relX_integrable`. The vector-valued AC FTC is established by scalar coordinate FTC and a.e. vector derivative, so integrability of the directional derivative and the endpoint variation bound are genuine. Builds: `lake build RepulsiveChaos.Fast.Impact.CrossNorm` 6706 jobs; `lake build RepulsiveChaos.Fast.Impact.Direction` 6922 jobs (after sync). `lake env lean /tmp/P4aAxioms.lean` exit 0, all 14 declarations standard axioms. Next P4.4–7 and assembly.

### 2026-12-24 — P: P4 closed, standard axioms

P4.1–3/P4.8 accepted on main 2e49a02. New `Fast/Impact/{ImpactAC,Variation,Endpoints,ImpactBound}.lean` prove exact P4.4–7 and assemble `impact_geometry` (frozen statement unchanged, only its body and import in shared Passages altered). The AC perpendicular residual cancels the full component of translation parallel to velocity, orthogonality of ω′ and ω comes from differentiating the unit norm; projected derivative bound uses Cauchy–Schwarz and the exact squared residual identity. Norm derivative at residual zero is zero by the local minimum (a.e. differentiability). Variation uses scalar AC FTC on each subinterval; endpoint estimate uses projective triangle plus two radius-normalized angles; minimum radius occurs strictly inside the excursion, hence orthogonality to W. All integrals in the assembly are genuinely integrable. `lake build RepulsiveChaos.Fast.Passages` passed (6972 jobs); `lake env lean /tmp/P4bAxioms.lean` exit 0, all 12 new declarations including the exact frozen `impact_geometry` standard [propext, Classical.choice, Quot.sound]. No changes to W2's theorems. Next P5.
### STRESS-REST A8–A14 reductions and B0/B3 (W1)

A11–A13 exactly closed in `Budgets.lean` (integrability and continuity, positivity, external budget bound and initial budget). `Increment.lean` implements A8 with explicit uniform cost input, measurable clipped exit weights, deep-exits increment, conversion of scaled path length and finite pair summation. `UniformBudget.lean` gives A9 from the two W2 counting inputs, and `Continuity.lean` proves the A10/A14 reduction from those inputs, including a Lipschitz estimate for the prefix supremum. These are genuine kernel-checked implications, not replacements of the frozen statements: D2 awaits W2's `retained_card_le` and `excursion_cost_le`, then the wrappers will be immediate. B0 `theta_facts` and B3 `crossing_sum_telescope` exactly closed in `Theta.lean`, `Crossings.lean`; the latter explicitly establishes injectivity of endpoint maps, disjointness by derivative signs, and finite unmatched error. Pinned build (6764 jobs) passed; all declarations printed in /tmp/w1-a14b3-axioms.lean are standard axioms only. Next B2 signed coarea, B4, and B1 once the locA bound is available.

### 2026-12-24 — P: P5 closed; claiming P6/P7

`Fast/Impact/{MixedTrace,TensorLoewner,TripleTensor}.lean` prove exact P5.1 and P5.2 and the frozen `weighted_triple_tensor` in Passages (body/import only). Mixed trace bilinear and nonnegative via decomposition of PSD matrices into rank-one sums using checked matrix square roots, and the rank-one identity with the cross norm squared. Weighted Loewner comparison reduces to the scalar centered variance identity and row/column caps; antisymmetric tensor sum counts unordered pairs twice. Weighted cross tensor estimate applies the checked transverse-family theorem to scaled vectors and normalized second directions, explicitly treating zero vectors; constant √48 ≤ 12. Empty label set included. `lake build RepulsiveChaos.Fast.Passages` successful (6978 jobs); `lake env lean /tmp/P5Axioms.lean` exit 0, all 25 declarations standard axioms only, no new placeholders.

Under the final ownership order (whoever finishes P/W2 line first), **P claims P6 and P7**. Checked origin/main 8777a9d and origin/dot/w2 10397c8, no competing claim; W2 still owns M5/P1/P2 and shared excursion-count/rank lemmas. I will work on independent P6 helpers first and not duplicate their work. No new hypotheses or statement changes.

### 2026-12-24 — W1: shared counting M5.1–M5.3/M5.5/P2.1 and D2 complete

`Fast/Count/Basic.lean` proves `lipschitz_deep_excursion_card`, `scaledR_lipschitz`, `retained_card_le`, `frame_weight_sum`, `excursion_cost_le` (plus two local norm bounds). The length count uses the two half-excursion lengths and disjoint intervals; the cardinal bound uses the previous finite enumeration. The cost uses normalized direction norm ≤ 1, projection/gradient bounds, and the lattice frame sum. Basic intentionally imports only earlier Stress.Rest.Enumeration and Stress.Chord.Weights, not Fast.PassageDefs (which imports Stress.Work and would create an integration cycle for D2); no passage definitions are needed. W2's remote tip was checked before starting, with none of these lemmas present. `Stress/Rest/Assemble.lean` gives exact unconditional A8, A9, A10 and A14, including `excursion_budget_facts_assembly` (the frozen D2 statement, not a conditional reduction). Both modules built successfully (6764 jobs) and all 11 declarations are standard axioms only. Team A: please attach the assembly to the frozen interface, splitting Setting to avoid an import cycle as needed. No other team's files edited.
### 2026-12-24 — P: P6 independent interfaces checked; rank reassignment received

P5 accepted main ca08fed, P6/P7 claim confirmed; P1 reassigned to P. Fetched origin/dot/w2 at 10397c8, no Count proofs there. New `Fast/Impact/{ForceRotation,TripleShell,TripleCube,ActiveGood}.lean` prove P6.1, P6.2, P6.4' and P6.7–9, P6.11, with force/active definitions verbatim. Direction normalization derivative proved pointwise with constant C₁=1; force projections summed without cancellation assumptions. Cube estimate includes arbitrary signed force parameter (negative gives zero stress vectors), with exact P6.9 signature. All independent modules build (6946 jobs on ca08fed); `lake env lean /tmp/P6aAxioms.lean` exit 0, 25 declarations standard axioms only.
**Two blueprint corrections** (not frozen statements): P6.8 `shell_force_bound` must have `0 ≤ p.sigma` for the first, near-shell part. Counterexample to the blueprint as written: σ=−1, λ=H=1, N=4, r=1/2, giving left √(1/2)>1/2=right. Actual StressData.Valid supplies the extra fact; the proved helper includes it. P1.2 `active_duration_cases` first clause is incorrectly quantified: `∀ e, ¬ ActiveAt ... e → duration=0` would imply duration=0 even if a different active excursion exists (take any inactive e). Replace by `(¬ ∃ e, ActiveAt ... e) → duration=0`; second clause unchanged. No stronger hypotheses on frozen statements. Moving immediately to P1.

### 2026-12-24 — P: P1 fully closed; rank interfaces available for W2/P6

P6a accepted and both blueprint corrections approved on main 5f9c513. P1 reassigned to P, origin/dot/w2 10397c8 had no P1 files. New `Fast/Count/{RankDuration,RankSums,RankThreshold,Ranks}.lean`: exact P1.1, P1.3–8, corrected P1.2 (approved), and helper interfaces. At most one active excursion by disjoint interiors, duration finite with no additional hypotheses; positive duration yields actual excursion. Sorted decreasing tuple and elementary reciprocal-square-root sum plus Mathlib harmonic bound give both row norms. Half-interval pigeonhole yields the exact rank inequality ℓmr²≤32c, hence C=√32 for threshold and 2√32 for the linear row sum. Squared sum uses the explicit k≤N^D logarithmic bound. Both original frozen `active_duration_finite` and `fast_ranks` now closed (only their bodies and import in shared Passages altered). `lake build RepulsiveChaos.Fast.Passages` 6992 jobs, `lake env lean /tmp/P1Axioms.lean` exit 0, 20 declarations standard axioms only. Verified on ca08fed (current main has independent BudgetFacts relocation; syncing after this checkpoint). W2 can use `active_duration_symm`, `fast_ranks_core` and `fast_ranks_sq` from Count/Ranks; no dependency on P6, count/swap, or open statements.
### 2026-12-24 — W1: B2 exact; B4 and B1 analytic reductions

`SignedCoarea.lean`: B2 exact, including integrability of the signed level sum via four positive coarea applications. `CompleteEnum.lean`: complete (not only deep) excursions have an a.e. finite rational-first-witness enumeration, giving a.e. measurability of endpoint sums. `PairLevel.lean`: general signed-coarea/telescoping bound with at most two unmatched crossings and constant 2*Cθ*CI; remains to specialize to ciSum (joint continuity of the locSecond chord integrand). `CorrectionBound.lean`: frame-summed uniform B1 bound from the F1 locSecond derivative cap, not yet the unconditional B1; awaiting Team A locA_facts. All four modules built (6762 jobs); 12 new declarations axiom-checked, standard axioms only. No statement changes.

### 2026-12-24 — W1: B4 exact

`Stress/Rest/PairSpecialize.lean`: proved smoothness of locA, joint continuity of locSecond by its iterated fderiv representation, time-clamped continuity of the chord integral and ciSum, and exact blueprint `pair_level_formula` via C1 radius extension. All 6 theorem declarations standard axioms only; build completed 6774 jobs. No statement changes. B1 waits for F1 locA_facts; proceeding with F13–F19 under the latest orders.

### 2026-12-24 — W1: F13, F18, F19

`Stress/Chord/CorrectionBudgets.lean` now has exact `theta_frame_sum`, `transition_eq`, `action_eq_and_pressure_le` and three nonnegativity/integrability helpers. Frame sums integrate the lattice bound on a unit interval, transition continuity uses the B4 chord lemma, and the action equality uses finiteness before converting from ENNReal; nonnegative kinetic density controls the pressure sum. Pinned build 6776 jobs; six declarations standard axioms only. Next F15–F17 and F14 (latter needs F1).

### 2026-12-24 — W1: F15–F17 exact

`CorrectionBudgets.lean`: exact `remB_budget`, `remCD_budget`, `remE_budget` now closed. B uses frame cap and D4 acceleration bound, CD uses physical small-v transverse and large-v weighted force budgets with explicit 1/H³ scaling (a factor 2 for the transverse norm suffices), E uses ext_sum via scaling and prefix bound. All required integrands proved integrable, including cutoff indicators. Pinned build 6778 jobs; eight new declarations standard axioms only. F14 and B1 await F1; preparing their reduced assemblies.

### 2026-12-24 — W1: exact B1 and F14 (all F13–F19 closed)

After merging main's F1, `CorrectionBound.lean` proves unconditional `correctionIntegrand_sum_le`; `CorrectionBudgets.lean` proves `phi_boundary` with uniform primitive cap and finite frame/pair cardinal bounds. Direct builds 6758 and 6782 jobs passed, all three new declarations standard axioms only. F13–F19 are all exact now; following the remaining transition correction section (B5–B11).
### 2026-12-24 — P: P6.3, P6.5, P6.6 closed; all fast ownership received

Synced main 6c17bea as 7bc7506; rebuild of Passages and earlier P6 modules successful (7024 jobs). New `Fast/Impact/{GoodRanks,NearBudget,CrossBudget,FastSourceBudget}.lean` prove exact P6.3 `impact_cross_budget`, P6.5 `omega_near_budget`, P6.6 `omega_fastsource_budget`. Active-good duration both finite and bounded by full active duration; row and square-row bounds inherited from unconditional P1. Near sources have uniform ℓ N^{-1/2} force and full prefix majorization via λk≤1 and T≤N^{5/12}; exterior-speed sources charge physical work by rescaling and unordered symmetry. P6.3 uses finite retained enumeration (W1), disjoint open interiors, genuine integrals and exact per-pair physical majorant. Builds of GoodRanks 6962, NearBudget 6990-target run (target built), CrossBudget 6966, FastSourceBudget 6992 jobs; axiom audits `/tmp/P6bAxioms.lean` (16), `/tmp/P6cAxioms.lean` (7), `/tmp/P6dAxioms.lean` (7) exit 0, all 30 declarations standard only. P6.4 exterior-duration budget, P6.10 shell triple budget and P6.12 assembly still open. Main 4ae6ce7 assigns **all fast section to P**, priority swap, P2, M5, then P6/P7. Fetched W2 before swap, origin/dot/w2 still 10397c8 with no Count work. Beginning swap now; no duplicate work.

### 2026-12-24 — P: P2.2 retained_tsum_swap checked

`Fast/Count/Swap.lean`, exact P2.2 statement in namespace RepulsiveChaos. Supports arbitrary trajectories, no StressData or finite enumeration hypothesis: disjoint nonempty open interiors yield a countable set of selected retained intervals; Tonelli on its subtype, indicator/restriction equality, and singleton-null endpoints convert Icc to Ioo. `lake build RepulsiveChaos.Fast.Count.Swap` passed (6946 jobs); `lake env lean /tmp/P2SwapAxioms.lean` exit 0, `retained_tsum_swap` standard [propext, Classical.choice, Quot.sound]. Available immediately for W1/long teams. Next P2.3 and fast exterior discard.

### 2026-12-24 — P: P2 fully closed

P2.2 accepted and merged; origin/main 4741281 synced. `Fast/Count/Exterior.lean` proves exact P2.3 `bad_excursion_count_le`, measurable active durations (countable selected support), the exterior row/physical budget estimate, and frozen `fast_exterior_discard` (original statement unchanged, proof and import only). No assumption of finite enumeration or integrability in P2.3; uses nonnegativity and Tonelli. The weighted duration count has both anchor contributions accounted for via symmetry and real exterior budget rescaling. `lake build RepulsiveChaos.Fast.Passages` successful (7020 jobs), rerun on main 4741281; `lake env lean /tmp/P2Axioms.lean` exit 0, repeated after sync, all 13 declarations standard axioms. The auxiliary `active_exterior_pair_integral_bound` will be reused for P6.4.
Fetched origin/dot/w2 at 10397c8 before M5, no Count files. Beginning M5.6 also needs an interface correction: its blueprint quantifies arbitrary e : ℝ×ℝ, but the endpoint velocity cap in its proof is furnished only when e.1/H, e.2/H ∈ Icc 0 p.T. Add these two endpoint-membership premises to this helper (already supplied by every retained excursion in the exact frozen trim statement). Otherwise frame velocities outside the physical interval can be arbitrarily large, with far frames of order that velocity receiving order-one weight. Reported for Team A approval; no frozen hypothesis change.

### 2026-12-24 — W1: B8, B9d exact; B9a statement issue

`Stress/Rest/FastEnds.lean`: B8 `fast_endpoint_excursions` exact, via injection of completed fast-marked excursions into signed crossings, coarea, force lower bound on [1/2,1], and physical time scaling. `Stress/Rest/RetainedSplit.lean`: B9d `i1CoreDeriv_le` exact (D²/D³ velocity-weight bounds, chord acceleration bound, support of ψ′ and ψ, positivity of the Hessian quadratic form). Build 6786/6784 jobs respectively; 7 declarations standard axioms only.

**STATEMENT_ISSUE B9a**: blueprint `correctionIntegrand_split` quantifies arbitrary `b : Frame`, but `c.Valid` guarantees only tests with `b ∈ c.frames` are smooth/admissible. Integral additivity can fail for arbitrary tests: take d=1, H=1, τ=0, b=0, both scaled velocities e₁, relative position +e₁, chord projection Z=(0,u), and φ(t,x)=x+t/x on x>0 (arbitrarily extend to x≤0). Choose c.frames empty, c.test b=φ, so hc is vacuous. Along u>0, ∇φ=(1/u,1), ψ(W)=1. D²χ(e₁)[e₁,e₁] is nonzero, hence I1's integrand has a nonintegrable 1/u term and its Bochner integral is zero; I2 has a nonzero finite constant integrand from Dχ(e₁)[e₁] ≠ 0. The sum is nonintegrable and also integrates to zero. Thus the stated unconditional equality is false. The usable lemma `correctionIntegrand_split_of_mem` is proved with `hb : b ∈ c.frames` (not a change to the given statement; chief please correct blueprint). All downstream frame-summed uses have hb.

### 2026-12-24 — W1: B10 exact, B6 analytic reduction

`FrozenBudget.lean`: B10 `frozen_level_budget` exact; instead of the measurable weighted swap, finite deep enumeration and disjoint open interiors give the nonnegative integral bound at each level. On retained excursions μ=1, so ell times the majorant equals remA+remB; both genuinely integrable, and F15 plus the chord budget closes the result. `Shallow.lean`: `generic_shallow_part_le` proves the level-integrated B6 from the shallow endpoint FTC bound; complete interiors disjoint, shallow band [1/4,1], and a finite interval of levels. Once F10 lands, specialize using B5. Build 6788 jobs, all nine declarations standard axioms only. B9a correction accepted on main.

### 2026-12-24 — W1: B9b direction estimate, F10 analytic infrastructure

`DirectionVariation.lean`: quantitative unit-direction variation modulo sign via the elementary bound min(|v−w|,|v+w|) ≤ 2 crossNorm and the bilinear difference identity, then F13 frame sum. `retained_i1_variation_of_ftc` gives B9b from the frozen-direction FTC. `CorrectionDeriv.lean` (new assignment F8–F12): joint C¹ dependence of the chord integrand on (Vi,Vj,n,Zi,Zj,u), C¹ parametric integral composed with an AC path, explicit derivative of this composition as integral of the state derivative. This is the F10 analytic infrastructure, not yet exact `ci_ac_deriv`. Next specialize to the AC state path, identify state derivative, then B5/B6, F8/F9/F11/F12 and frozen-direction variants. Builds 6786/6780 jobs, 8 new declarations standard axioms only.
### 2026-12-24 — P: M5 and P6.4 closed; shell cube averaging verified

Synced main e84dd8c (P2 accepted, M5.6 correction approved). `Fast/Metric/{FrameTail,TrimAffine,TrimBudget}.lean` prove M5.4, M5.6 and M5.7; the original frozen `trim_frame_budget` is now closed. Lattice shell bound via disjoint radius-1/3 balls and annulus volumes (quadratic shell cardinal), then geometric decay; M5.6 only needs the first endpoint in the physical time interval because frame weight is a minimum (chief's approved both-endpoint interface follows immediately). The cost bound is uniform over any retained selection. Polynomial times exp suppression is explicit for every N≥2. `lake build RepulsiveChaos.Fast.Metric` 6988 jobs; all 10 new/changed declarations in /tmp/M5axioms.lean standard only.

`Fast/Impact/ExteriorBudget.lean` proves exact P6.4 `omega_exterior_budget` using P2.2 and `active_exterior_pair_integral_bound`; no new assumptions. 6964 jobs, standard axioms. `Fast/Impact/{ShellGrid,ShellGridTime,ShellWeights}.lean` prove the P6.10 cube selection, translation average and weighted bin estimate (8 standard-only declarations, builds 6868/6870/6980 jobs). Plane pressure is taken as an explicit auxiliary input to the generic averaging lemma so the helpers themselves use no sorryAx; actual application will use `cube_pressure_bound`. The bin radius accommodates relative velocities ≤2 rather than ≤1. Good active durations are symmetric. `fast_triple_grid_time` yields the constant 12 L C R J^(3/2) for a selected triple weight bounded in each cube by L times the three plane pressure densities.

P6.10 remaining: choose the small c of checked P3 geometry (blueprint helper quantifies arbitrary c≤1, but P3 lower bound on speed and upper bound 2 require the small c; the frozen P6/P7 conclusions existentially choose c). Need use common c for P6.2 and shell reduction; no strengthened frozen hypotheses. Then specialize to near and dyadic far shells, assemble P6 and P7. No other sections touched.

### 2026-12-24 — P: P6.10 shell summation closed relative to cube pressure

New `Fast/Impact/{ShellSpecialize,ShellForce,ShellMeas,ShellIntegral,ShellDyadic,ShellSeries,ShellBudget,ShellUniform}.lean`. `shell_triple_budget_of_input` proves precisely the quantitative bound of P6.10 with A=1, for the common small-c geometry of P3 (`FastGeometryAt c K`, independently proved achievable by `fast_geometryAt_exists`). The helper has the already-declared cube pressure bound as an input so its axiom audit is standard even while that theorem depends on open stress action. P3's geometry is used only on the unique selected active good interval; the actual shell predicates cover all intermediate/far sources. The near shell and dyadic R=2^k far shell use side 16R and the checked force bound. Measurability of the actual force sums on the restricted prefix is proved by clamping, countable excursion support, and measurable force/normalization factors. The resulting radial factor is exactly 2 sqrt(ell) (2^(-1/2))^k, summable and bounded by 8 sqrt(ell); the near factor is sqrt(ell) N^(sigma/2). No finite cutoff in shell index. `lake build RepulsiveChaos.Fast.Impact.ShellUniform` 6998 jobs; `lake env lean /tmp/P6shellaxioms.lean` exit 0, all 29 new definitions/theorems standard axioms only. P6.12 will use the common P3 geometry and actual cube pressure theorem; existing frozen statement unchanged. Next integral rotation assembly and P7.

### 2026-12-24 — P: P6 assembly complete, including T ≤ N^(1/2)

Chief accepted P6.10 and requested half-power horizon for Part F (main 5bf8d22). Proved `omega_near_budget_half` with the exact cancellation s N^(-1/2)≤1; original `omega_near_budget` is its checked specialization (statement unchanged). New `Fast/Impact/{RotationBudget,RotationSum,ImpactCharge,ForceSum,ImpactScalars,ImpactAssemble,ImpactHalf}.lean`: exact rotation charge (swapping retained intervals, two anchors counted once by ordered/unordered symmetry), P6.2 at common P3 geometry, P6.11 under integral, scalar budget bounds, and P6.12 with the half-power horizon. `fast_impact_budget_of_inputs` is entirely standard-axiom checked and takes precisely the declared cube pressure and physical budget proofs as inputs, with finite J. `fast_impact_budget_half_at` uses one fixed c from P3 (for P7), `fast_impact_budget_half` chooses it existentially; frozen `fast_impact_budget` is now proved by specialization without changing its statement.

`lake build RepulsiveChaos.Fast.Passages` completed 7082 jobs. `lake env lean /tmp/P6finalaxioms.lean` exit 0: 22 new/changed declarations standard only (including whole independent P6.12 assembly and original/half near estimates); the 3 final wrappers depend transitively on the pre-existing D3a `stress_action_bound` sorryAx (also via `stress_three_budgets`). No new sorry or axiom. On this branch `cube_pressure_bound` itself now reports standard axioms. Once chief closes D3a, exact final impact theorems will be axiom-clean. Next P7, using same c and half-power horizon.

### 2026-12-24 — W1: F10 exact

`Stress/Chord/CorrectionDeriv.lean`: `ci_ac_deriv` now has the exact F10 statement, with the AC state path and its explicit a.e. derivative, the differential of the local Hessian field along the moving direction, and the pointwise directional derivative identified through a straight line in the finite state space. Apply the already proved parameter-integral chain rule and multiply by the smooth ψ. Pinned Lean target build succeeded (6780 jobs). B5/B6, frozen I1/I2 FTC and shell budget next. Cloud workspace was reset; pinned toolchain and exact dependency cache restored without changing manifests.
### 2026-12-24 — P: P7.1–8 verified

New `Fast/Passage/{Basic,Gap,Velocity,AffineFrame}.lean`: exact P7.1 (H>0 only, not speedScale), P7.2, P7.3, P7.5–8. P7.4 is `excursion_velocity_osc_at` for the common small-c geometry, as required by P6/P7 consistency. Its proof uses the elementary Young inequality with d=e.2−e.1: dimForce ≤ 4λ√((1+r)^−3) ≤ 2λ(d(1+r)^−3+1/d). Integrating over an active good interval yields internal acceleration ≤2(c+ℓk)≤4; exterior cost ≤2K from d⁻¹≤2K by P3 geometry. Thus individual oscillation ≤4+2K, uniformly in starting velocities. P7.8 uses the adjoint of the contractive spacetime projection and checked rank-one sine bound; supporting slope makes supportGap exactly global Bregman slack (no need for endpoint ball membership in P7.8). Builds Basic 7078, Velocity 7080, AffineFrame 7086 jobs; /tmp/P7basicaxioms.lean exit 0, all 20 new declarations standard axioms only. P7.9–11 remain. P7.9 helper in blueprint only assumes ConvexLip but uses the ambient gradient of the test on a chord; P7.8 requires AdmissibleTest (smoothness), and final FrameTests.Valid supplies this on every frame. Will state P7.9 on valid tests, with common P3 geometry, not alter frozen theorem. P7.10 uses the kinetic metric integrals with no need for additional horizon restriction.

### 2026-12-24 — W1: B5 and B6 exact

`CorrectionFTC.lean`: restricted-interval FTC from F10, `correctionIntegrand_ftc` with the chief-approved frame hypothesis, and `shallow_part_le` specialised via the C¹ radius extension and absolute-derivative integrability on the shallow shell. Pinned build succeeded (6792 jobs); all four new declarations use only propext, Classical.choice, Quot.sound. No statement changes.
### 2026-12-24 — P: entire FAST section assembled, half-power horizon

P6 accepted. P7.9–11 now proved: `Fast/Passage/{Kinetic,KineticRow,AffineGap,AffineMetric,AffineExcursion,Count,GoodBudget,Assemble,Half}.lean`. P7.9 valid-test version `affine_excursion_le_at` uses exactly the common P3 `FastGeometryAt c K`, a minimizing impact point, the marked ball, real metric-gap estimate, and weight comparability exp(6+2K). P7.10 `affine_kinetic_budget` exact statement uses actual measurable clamped one-label densities and the active row swap; the kinetic scale integral is dominated by the existing marked action majorant. The κ offset costs ≤4ℓ k² by retained cardinal count. P7.11 `fast_passage_budget_of_impact` is independently axiom-clean relative to the existing finite impact estimate; the two final wrappers `fast_passage_bound_half` (T≤N^(1/2)) and the unchanged frozen `fast_passage_bound` specialize it with the *same c* as P6, using existing D3a for finiteness. No further use of 5/12. All own fast sorries removed.

Pinned `lake build RepulsiveChaos.Fast.Passages` passed 7112 jobs, no sorry declaration warning in Fast/Passages. `lake env lean /tmp/P7finalaxioms.lean` exit 0: 25 further helper declarations standard [propext, Classical.choice, Quot.sound]; 2 final wrappers transitive sorryAx only via existing `stress_action_bound`. Full FAST relative proof completed, no new axiom/sorry. Request Team A merge and repeat wrapper audit when D3a closes. Beginning STEP-REST per orders.

### 2026-12-24 — W1: B7 exact

`Stress/Rest/ShellDerivative.lean`: `shell_ciDeriv_pointwise` and `shell_derivative_budget` prove the shell estimate using the small Young coefficient and separate frame, scale and chord budgets. Pinned build succeeded (6792 jobs); both declarations use only propext, Classical.choice, Quot.sound. Next B9b/c and B11.
### 2026-12-24 — P: STEP-REST statement corrections flagged before coding

Synced main 2d851b6 into dot/p (cf9b2d6). P7.1–8 and valid-test correction accepted; full P7 checkpoint 027da41. Initial STEP-REST build is rebuilding shared CoulombCutoff dependencies due the new main.

**SM4** as written lacks a sign premise: take S=∅, R nonempty, N≥2, C<0. Every clause of SmallStepGeometry is vacuous, but the asserted 0≤C·logScale N·|R| fails. Correct auxiliary `remove_components` by adding 0≤C·logScale N (all uses have positive geometric C and N≥2); alternatively bound max(0,C·logScale N). No frozen statement change.

**RP5** `force_secant_three` as written is false inside the soft core. Fix N≥N₀ and F=coreForce ε σ, y=0, x=t e₁ with 0<t<ε/2. Then ρ=max(ε,|y|)=ε, and the claimed bound is O(q C ε^{-3} t) while the true norm is q ε^{σ-3} t^{1-σ}; the ratio (ε/t)^σ diverges as t→0. The factor (core/ρ)^σ is identically 1 when |y|≤core, so it cannot repair the singular derivative. Correct the small-core term to ε^{-2} (|x-y|/ε)·(ε/max(|x-y|,|y|))^σ with the zero-difference case defined as zero (or use |y| when |y|>0, plus a separate Hölder bound at y=0). RP7 then needs the true sub-core dwell estimate ∫ |R̄|^{-σ} (σ<1), from the paper's projection/dyadic argument; measure-zero zeros handled separately. This is a blueprint correction, not an added hypothesis to any frozen theorem. I will prove the actual secant interface rather than the false one.

RP1 verified in `Step/Rest/Scales.lean`: exact `relative_scale_facts` all four exponents, plus general log-power domination and logScale≥1. Direct pinned `lake env lean RepulsiveChaos/Step/Rest/Scales.lean` exit 0; /tmp/RPscalesAxioms.lean exit 0, all 3 declarations standard only. Independent Setting/Basic import avoids heavy downstream step dependencies. Full STEP-REST initial build still recompiling updated A/Long dependencies (8929/9514 jobs at 03:20). SM and price helpers drafted, not yet checked; they are not included in this checkpoint. Latest main c290ba0 accepts P7 (027da41) and orders STEP-REST followed by LONG part E if W2 has not already completed it.

RP5 obstruction is now machine-checked in `Step/Rest/SecantObstruction.lean`, declarations `core_secant_uniform_linear_false` and `RP5_core_claim_false` (latter exactly negates the displayed core-kernel bound in RP5 for every N≥2, δ, σ>0 and real C). Direct pinned Lean exit 0 and /tmp/RP5ObstructionAxioms.lean both standard axioms only. It requires no trajectory or upstream estimates. Corrected RP5 secant and actual RP7 sub-core dwell are needed; do not adopt the false blueprint. Full initial STEP dependency rebuild at 9209/9514 jobs (03:22).

RP3 generic analytic dwell layer verified independently in `Step/Rest/{DwellGap,DwellMeasure}.lean`: `time_gap_from_velocity` from relative velocity deviation, `dwell_sublevel_measure` by interval diameter, `dwell_inverse_square` via countably many dyadic shells (8A/(ru)), and `dwell_inverse_linear` via J finite shells (4AJ/u). This avoids a monotonicity assumption on radius, and is independent of D3a. Both pinned direct Lean file checks and /tmp/{DwellGap,DwellMeasure}Axioms.lean exit 0; all four declarations have exactly [propext, Classical.choice, Quot.sound]. Specialization to the actual reference path and RP4 weighted double dwell are next.

RP4 analytic layer and RP8 finite algebra independently checked in `Step/Rest/{DoubleDwell,PriceAlgebra}.lean`: `nested_time_integral` via FTC and integration by parts, `double_dwell_of_single` via the two reciprocal integrals and the time-gap estimate, `price_sum_algebra` for arbitrary finite decidable adjacency with positive radii/speeds, using b D³/r=b²u and u≤C₀L. Both are generic lemmas, not assumptions to replace the paper estimates. /tmp/DoubleDwellAxioms.lean and /tmp/RPpriceAxioms.lean passed pinned Lean with all three declarations exactly [propext, Classical.choice, Quot.sound]. Full dependency rebuild reached 9505/9514 jobs; actual path specialization remains.

### 2026-12-24 — W1: B9b exact

`Stress/Rest/FrozenFTC.lean`: the fixed-direction I1 chord state has the AC path and explicit derivative, using the parameter-integral chain rule and smooth ψ. Combining the subinterval FTC with the checked rank-one direction variation proves `retained_i1_variation` exactly. Pinned Lean checked the file; all five new theorems use only propext, Classical.choice, Quot.sound.

### 2026-12-24 — W1: B9c exact

`Stress/Rest/AffineVariation.lean`: `retained_i2_variation` uses the frozen affine vector, the explicit AC coefficient derivative, and the endpoint comparison at the smaller frame weight. Pinned Lean build succeeded (6796 jobs); all nine new theorems use only propext, Classical.choice, Quot.sound. No statement changes.
SM1–SM4, RP2 and RP3 (exact reference-pair dwell including integrability) now checked in `Step/Rest/{Monotonicity,RemoveComponents,EdgePrices,ReferenceDwell}.lean`. The SM4 wrapper uses Team A's approved `0 ≤ C` premise. RP3 uses uniform field bound for relative velocity change, actual reference launch at either endpoint, the exact scale core/D=N^δ D, and projection if launch speed ≥ r/D (otherwise step length gives the clamped gap). No absolute velocity bound used. `lake build RepulsiveChaos.Step.Rest.ReferenceDwell RepulsiveChaos.Step.Rest.RemoveComponents RepulsiveChaos.Step.Rest.DoubleDwell RepulsiveChaos.Step.Rest.PriceAlgebra` passed 9530 jobs. /tmp/{SMmono,RemoveComponents,EdgePrices,ReferenceDwell}Axioms.lean all exit 0: 23 declarations exactly [propext, Classical.choice, Quot.sound]; no inherited sorryAx. Latest main 360a153 approves both SM4 and RP5 corrections. Next actual RP4, corrected RP5, RP6/7; no frozen statement altered.

### 2026-12-24 — W1: B11 endpoint and shell infrastructure checked

`Stress/Rest/TransitionBounds.lean`: finite shallow families have a uniform absolute endpoint-increment bound by the shell derivative integral; retained endpoint increments are bounded in ENNReal by direction and affine variations plus the integrable frozen majorant. Verified all eight theorems with standard axioms only. This supplies the pointwise terms of the final transition-level assembly.
RP4 exact reference double dwell and RP7 core visit speed/projection verified in `Step/Rest/{DoubleDwellActual,CoreVisit}.lean` (7 additional axiom-clean declarations). The number of shells J ≤ 5L uses the checked ratio ρ/r ≤ N² from actual component diameter plus co-moving position error; the double dwell constant is 112. Crucial to RP7, the unclamped small-radius projection estimate is **not** obtained by dropping the clamp from RP3. The paper's strict price clause and r≤2ε imply u>8ε/D: if u≤8ε/D, p q²D²/ε⁵≤2048, contradicting N^(5/6−41δ/8)→∞. Thus u=|Ulaunch| and the checked relative velocity deviation is <u/2, which yields the actual unclamped gap. This resolves the potential slow core-visit issue without hypotheses. `lake build RepulsiveChaos.Step.Rest.DoubleDwellActual RepulsiveChaos.Step.Rest.CoreVisit` passed 9530 jobs, /tmp/{DoubleDwellActual,CoreVisit}Axioms.lean exit 0, all [propext, Classical.choice, Quot.sound]. Remaining RP7 tiny-shell integral and RP5 corrected pointwise force bound, RP6 bootstrap.

RP7 sub-core residence completed in `Step/Rest/CoreDwell.lean`: `core_power_dwell` by descending dyadic shells with geometric ratio 2^(σ−1)<1, `core_zero_measure` (unclamped gap implies at most one zero), and `reference_core_power_dwell` on the actual priced reference trajectories. This gives integrability and ∫1_{|R̄|≤2ε}(2ε/|R̄|)^σ ≤ C(σ) ε/u, treating empty visits separately and checking zero-set nullity. `lake build RepulsiveChaos.Step.Rest.CoreDwell` passed 9528 jobs; /tmp/CoreDwellAxioms.lean exit 0 all three declarations standard only. The RP5 core secant is being proved by scalar coefficient min(ε^(σ−3)r^(−σ),r^(−3)), whose monotonicity and r³-scaled monotonicity handle the join at ε directly.
### 2026-12-24 — W1: D6 transition and stress action closed

`Stress/Rest/TransitionAssembly.lean`: exact B9a alias `correctionIntegrand_split` (approved frame membership), measurable fast-level count, finite complete-excursion classification, the absolute complete-level bound with the shell coefficient untouched, and exact B11 `transition_correction_bound_assembly`. The authorised one-line derivation now closes `RepulsiveChaos.transition_correction_bound` in `Stress/Correction.lean`; no import cycle. `lake build RepulsiveChaos.Stress.Correction` succeeded (6830 jobs). The six new theorems and the four public stress bounds (`transition_correction_bound`, `stress_action_bound`, `pair_correction_bound`, `stress_chord_bound`) depend only on propext, Classical.choice, Quot.sound, no sorryAx. All frozen statements unchanged.

Heartbeat repair: AffineVariation now builds at default settings (removed both file-level options); FrozenFTC's `i1StateInner_directional` has local 2,000,000 (default 200,000 timed out); TransitionBounds local 1,000,000 only on `retained_endpoint_variation`. TransitionAssembly local 3,000,000 heartbeats and maxRecDepth 4000 only for `correctionLevel_bound`, `complete_level_budget`, `transition_correction_bound_assembly`. Rechecked the repaired Affine and TransitionBounds all standard axioms. Next FINAL-PROOFS A–D as ordered.

### 2026-12-24 — W1: FINAL-PROOFS list A complete

`Final/Proofs/Elementary.lean`: exact FA4 `gronwall_integral` (continuous clamp, integrating factor), FA5 `abstract_stop_bound`, FD2 `small_N_constants`, FD3 `marginal_arith`, FD4 `kl_per_particle_arith`, FE3 `linear_core_residence_proof` (explicit hyperbolic orbit with small initial radius). Pinned build succeeded (6406 jobs). All six declarations standard axioms only; statements unchanged, default heartbeat allowances. Next list B.

RP5 corrected statement fully checked in `Step/Rest/ForceSecant.lean` (15 declarations, including softCoeff). The proof uses min(ε^(σ−3)r^(−σ),r^(−3)) at positive radius, decreasing and with r³-scaled multiplier increasing; thus the join at ε is automatic. The homogeneous core estimate includes x=0 or y=0. The radial-cutoff estimate is uniform for **every positive cutoff radius**, not just R≥3ε, using the plateau test plus |χx−χy|≤4L|x−y|/|y| when |x−y|≤|y|/2, and the force size otherwise. This stronger result is needed for RP7 because PhysicalStep.Valid permits arbitrary varying c₀>0 with no uniform lower bound. `force_secant_three` has exactly the corrected blueprint signature, obtained from `force_secant_three_uniform`. `lake build RepulsiveChaos.Step.Rest.ForceSecant` passed 6832 jobs; /tmp/ForceSecantAxioms.lean exit 0 all 15 declarations standard only. No new axioms or frozen edits. Next RP7 conditional on relativeError≤1/2, then RP6 bootstrap and RP9.

### 2026-12-24 — W1: STATEMENT_ISSUE in blueprint FA6

`stopped_integral_inequality` quantifies over arbitrary `Cext : ℝ` without `0 ≤ Cext`. This is needed, not just for the proposed monotone-envelope proof. For any admissible data with T>0 and a good initial configuration, take τ=0 and Cext=-4/T (with CB, γ positive and B0,L0 supplied by FA2/FA3). All exterior and near test conditions up to τ reduce to zero integrals at 0; any permitted mesh contains 0. The conclusion at t=0 would read 0 ≤ (3-4) likelihoodScale δ N, impossible for N≥2. Please approve adding `(hCext : 0 ≤ Cext)` to the FA6 helper only; this is supplied by the exterior theorem with a positive constant. The frozen likelihood statement stays unchanged. I continue FA8, FA1, FA3, FA7, FA2 in the meantime.
### 2026-12-24 — P: FAST transitive audit after W1 closed stress

Synced Team A main 7c18666 (D6 closure). `RepulsiveChaos.Fast.Passages` rebuilt; `lake env lean /tmp/FastPostStressAxioms.lean` exit 0: `stress_action_bound`, `fast_impact_budget`, `fast_impact_budget_half`, `fast_passage_bound`, `fast_passage_bound_half` all depend on exactly [propext, Classical.choice, Quot.sound], no sorryAx. Thus FAST is now unconditionally axiom-clean, including the half-power horizon variants for Part F. No FAST file changed by me.

RP7 integrated secant (conditional only on RP6 relativeError≤1/2) and RP6 infrastructure verified in `Step/Rest/{ForceDifference,WeightedDwell,ComponentForce,BootstrapAlgebra,BootstrapForceBound,Barrier,Duhamel}.lean`. `edge_force_difference_of_relative` is stronger than RP7's bound with extra D³/r: C L b·relativeError, including integrability and arbitrary positive tuning, using the actual null zero set. `reference_pair_weighted_dwell` controls the full-step |t−v| weighted integral for both launches. `reference_pair_dist_upper` gives (4Cgeom+2)L D for reference separation without absolute-position dependence. ComponentForce's sorted-edge row bound sums each component edge at most twice, separates the self edge and exterior acceleration. `bootstrap_rhs_small` gives ≤1/4 from RP1/2 and prices; `core_force_close` gives 4/ρ² while the bootstrap holds; `finite_prefix_barrier` proves the first-exit argument for both directions, and `duhamel_relative_norm` handles oriented double integration rigorously. All seven modules built together (9584 jobs); /tmp/{ForceDifference,WeightedDwell,ComponentForce,BootstrapAlgebra,BootstrapForceBound,Barrier,Duhamel}Axioms.lean exit 0: 17 declarations standard axioms and sortedEdge no axioms. The post-main stress build also completed 9566 jobs. Remaining RP6 actual assembly, RP7 wrapper, RP9.

### 2026-12-24 — W1: FA8, FA1, FA3, FA7 verified

`Final/Proofs/LikelihoodPrep.lean`: exact `transportsReference_exists`, `scoreSum_core_split`, `likelihood_lipschitz`, `likelihoodBad_measurable` (clamped rational dense set; no uncountable measurable union). Lean target build and individual #print axioms succeeded; all four standard axioms only. FA6 correction accepted; working FA2/6 and remaining final proofs.

### 2026-12-24 — W1: FA2, corrected FA6, and all list C proofs verified

`Final/Proofs/LikelihoodIntegral.lean` exact `likelihood_integral_formula` uses the measurable derivative, finite-interval FTC, both integrable score terms and bounded bias. `StoppedIntegral.lean` proves `stopped_integral_inequality` with chief-approved hCext only, choosing N₀ so the combined polynomial error, bounded bias and mesh interpolation each cost at most p. `Entropy.lean` proves the seven declarations including FB1–FB4: density slice measurability, product-law probability and density, likelihood integrability, strictly positive ratio (1 on the null exceptional set), change of variables, exact entropy identity. `Marginals.lean` proves FC1–FC3: equivariance, probability, finite marginal KL, block-superadditivity and squared half-TV. Lean builds passed; all twelve new declarations across these four files have only propext, Classical.choice, Quot.sound; no sorryAx, no new assumptions except approved FA6 hypothesis. FA9 and D assembly next; upstream Endgame dependencies rebuilding from accepted main.
### 2026-12-24 — P: RP6–RP9 complete, exact relative comparison

`Step/Rest/{RelativeDuhamel,WeightedDwell,BootstrapPrefix,RelativeBootstrap,RelativeAssembly}.lean`: exact dual-launch relative displacement ODE and Duhamel, sharpened RP3 bound ≤ C b (no log, required for other-edge terms), actual prefix estimate, simultaneous first-exit argument, exact `relative_bootstrap`, exact `edge_force_difference`, and exact `relative_pair_comparison_assembly` (RP9). The continuum relative field is bounded by Cdata times the reference separation O(L D), hence the double integral costs O(L D³/r); no artificial third-body secant remainder is needed. RP9 uses finite price algebra and an exponent Kboot+Kgeom+4. `lake build RepulsiveChaos.Step.Rest.RelativeAssembly` passed 9594 jobs. /tmp/{RelativeDuhamel,WeightedDwell,BootstrapPrefix,RelativeBootstrap,RelativeAssembly}Axioms.lean all exit 0, 14 audited declarations standard [propext, Classical.choice, Quot.sound]. In particular `relative_pair_comparison_assembly` is unconditional axiom-clean, not using the open frozen `relative_pair_comparison`. Team A can move its wrapper/definition layout to close the frozen theorem in Step/Prices.lean; no file outside Step/Rest and this report edited.

### CP referee flags before coding

1. CP6 `exterior_rows_L2` assumes only integrability of the row norm, not its square. In Lean a nonintegrable square has Bochner integral 0, so its displayed integral bound alone does not imply the Cauchy–Schwarz conclusion (e.g. t^(-3/4) on (0,1), integrable but square nonintegrable). Add square integrability to this AUXILIARY lemma; both actual arrays have continuous rows on the compact step, giving it without a new frozen premise.
2. CP6b `column_packing` pointwise bound is not uniform in arbitrary valid step tunings as currently quantified. The blueprint proof itself has q/side³=c₀⁻³, and the reference separation side/2 needs o(D)≪c₀D. PhysicalStep.Valid allows c₀ arbitrarily small, depending on N/configuration. At a degenerate step a=b, all integral clauses of SmallStepGeometry are zero and reference equals physical; two labels in distinct separate components at distance O(side) contribute q/side³, arbitrarily large as c₀→0. Paper tuning is fixed before N. For the auxiliary pointwise packing lemma, fix c₀>0 or give a fixed positive lower bound for it. The frozen comparison_from_prices also quantifies over arbitrary s, so this issue must be resolved at the frozen interface or via a different uniform integrated column argument; I will not strengthen it without Team A's decision. RP5 was deliberately proved for arbitrary cutoff radii, so RP9 does not suffer from this issue. Continuing independent CP1–CP5 first.

### 2026-12-24 — W1: FA9 and D core assembly checked, pending exact upstream wrappers

`Final/Proofs/LikelihoodStopCore.lean`: `likelihood_stop_removed_of_tests` is kernel-checked with standard axioms only, abstracted over precisely the two existing near/large tests (their tuning, size predicate and signed work function; instantiated by the real definitions in the pending exact wrapper). It uses the chief-corrected FA6, absorption of the fixed large-work coefficient via a smaller common γ, and intersection of the three measurable good sets. Build passed 6942 jobs.
`ConclusionCore.lean`: `core_inv_sq_le`, `likelihood_poly_tail_absorbs` for arbitrary positive exponential rate, `expected_likelihood_bound_of_stop` and `repulsive_main_from_plan_of_stop` all checked standard axioms only (6930 jobs). These take exactly the existing stop-removal conclusion as input. The full wrapper drafts have the exact frozen FA9 and FD1/FD5 statements and will call these verified core proofs with the actual upstream theorems. Awaiting compilation of the full Blocks.Endgame dependency graph (no own sorry introduced).
CP1–CP6 verified in `Step/Rest/{Rows,LabelDuhamel,Remainder,ScaledError,Incident,RowL2}.lean` (29 declarations, all standard axioms only). CP1 and CP4 exact row identities; CP2 exact oriented phase remainder via the actual label ODE and weighted impulse integration (continuity of both arrays); CP3 exact scaled-error absorption using reference Lipschitz and Cdata·D²≤1/2, no Gronwall input. CP5 generic two-endpoint incidence identity and L² summation; a further small sign omission: Cm can be negative when S=∅, producing a negative RHS in CP5. Correct auxiliary `internal_L2` by hCm:0≤Cm (actual use positive). CP6 corrected auxiliary takes square integrability; `step_exterior_row_continuousOn` discharges it for both actual arrays. `lake build RepulsiveChaos.Step.Rest.Remainder RepulsiveChaos.Step.Rest.ScaledError RepulsiveChaos.Step.Rest.Incident RepulsiveChaos.Step.Rest.RowL2` passed 9606 jobs; /tmp/{Rows,LabelDuhamel,Remainder,ScaledError,Incident,RowL2}Axioms.lean all exit 0, standard axioms only. CP7's pointwise exterior secant in progress. Also CP7 currently supplies a column bound only on the reference array, whereas the paper L763 uses inverse-cube factors at **both** positions, so both physical and reference column bounds should be supplied/proved (physical packing easier). I will pursue uniform pointwise secant independent of tuning; please resolve the CP6b frozen quantifier issue.

### 2026-12-24 — P: CP6b and CP7 complete under chief's corrected fixed tuning

Merged main ac3c9e7, retained corrected library tuning binders; Rows now imports Step.Comparison.Defs. `Step/Rest/{ExteriorSecant,RowColumn,ExteriorComparison,Packing,ColumnDyadic,ColumnPacking,ExteriorAssembly}.lean` prove the exact corrected CP6b `column_packing` and CP7 `exterior_secant`. Stronger packing on **both** arrays proved (no extra frozen premise): use small displacement relative to the fixed side to separate reference components, bounded multiplicity of balls (overlap only in same component), volume scaling, then finite dyadic shell sums plus far tail qN=1. No selection of component representatives is needed. Constants fixed before N (explicit c₀⁻³); the pointwise exterior secant itself is uniform even for side below core, using scalar monotonicity and cutoff support, both endpoint distances. Row/column integral algebra retains all sources including omitted. CP7's explicit reference column premise is redundant because both columns are now proved. `lake build RepulsiveChaos.Step.Rest.ExteriorAssembly` passed 9610 jobs; /tmp/{ExteriorSecant,RowColumn,ExteriorComparison,Packing,ColumnDyadic,ColumnPacking,ExteriorAssembly}Axioms.lean exit 0, all 24 declarations exactly standard axioms. Continuing CP8 linear/square bound and CP9 score work. Main's relative_pair_comparison wrapper is now proved.

### CP8 exact linear/square budget closed

`Step/Rest/{InternalRows,InternalBudget,InternalDifference,SquareBudget,RemainderBudget,LinearBudget}.lean` prove the exact corrected `lin_bound`, unconditional relative to its stated premises (no additional hypotheses). The internal row support uses actual separation and the reference-contact deletion clause (all sources, even omitted). Incident edges counted only twice; physical internal impulse ≤4 C_dwell b_e and degree ≤Cgeom L; the price square bound yields the required square sum with no reliance on an unjustified vanishing reference interior. CP2 controls remainders by the actual force difference; split into internal difference (RP9), exterior difference (CP7 with proved both columns), and continuum Lipschitz field. `lake build RepulsiveChaos.Step.Rest.LinearBudget` passed 9646 jobs; /tmp/{InternalRows,InternalBudget,InternalDifference,SquareBudget,RemainderBudget,LinearBudget}Axioms.lean exit 0, all 13 declarations standard only. CP9 projection O(R) bounds derived via translated density, checking now; then CP9 score work and CP10.

### 2026-12-24 — W1: FINAL-PROOFS A–D and all four frozen Main statements implemented

`Final/Proofs/LikelihoodStop.lean` instantiates the kernel-checked FA9 core with the actual StepTuning.Valid, exact size predicate, largeWork, inner_primitive_comparison and large_work_test. `Final/Proofs/Conclusion.lean` provides FD1 and FD5 with the exact stop-removal theorem. `Final/Main.lean` replaces the four existing sorry proofs by the corresponding exact derivations, preserving all statements. No new sorry, axioms or assumptions. `Setting/Law.lean` untouched.

**Upstream integration BLOCKER:** main 134a2a4 deletes both `mixedImpulse` and `RegularOccupation` from Blocks/Selection.lean, without relocating their definitions. The pinned target build `lake build RepulsiveChaos.Final.Main` fails at Selection.lean:55 with unknown RegularOccupation. Chief notified; restore the exact two declarations from 134a2a4^ (e.g. move them to Blocks/Defs.lean after the definitions they use). No Team A file edited or pushed. To check the W1 proofs independently, compiled a separate temporary overlay with precisely those two declarations restored verbatim in Selection, then the unchanged Rescale, Impulse, Endgame, W1 LikelihoodStop, Conclusion and Main in order, Lean v4.37.0 with autoImplicit=false and relaxedAutoImplicit=false (exit 0). No other upstream changes. The original main build remains blocked until restoration; repeat the main build after Team A's repair.

`#print axioms` in this actual-signature overlay: entropy_likelihood_identity and entropy_to_marginals use only propext, Classical.choice, Quot.sound. likelihood_stop_removed_assembly, expected_likelihood_bound, repulsive_main_from_plan_assembly and the frozen likelihood_stop_removed and repulsive_main_from_plan additionally inherit sorryAx from the existing inner_primitive_comparison and large_work_test (each audited and still open in main). The two abstract cores and all other W1 proofs were separately kernel-checked standard-only, as above. No independent W1 proof blocker remains. All four public statements preserved; chief owns integration and the remaining upstream inputs.

### 2026-12-24 — P: CP9 and CP10 complete, exact corrected comparison_from_prices

`Step/Rest/{NearProjection,CentredDifference,RingSecant,OrderedRows,RingDifference,SmallDifference,WeightedNear,NearBudget,AbsoluteWork,ComparisonAssembly}.lean` prove CP9 and exact fixed-tuning `comparison_from_prices_assembly`. Projection O(R) norm and Lipschitz bound via translation onto the spatial density and L¹ kernel (12πR); the score has global uniform norm and Lipschitz bounds from RepulsiveData. The near kernel splits into the small cutoff and the ring, with uniform two-position ring secant (difference of exterior kernels). Summing individual force differences on retained pairs before their row norms gives O_L(D); weighted small reference forces use incident prices, the actual square-error budget and bounded component degree; weighted ring reference forces use premise 3 and symmetry exactly. The projection cost is O_L(RD Σ d_i)=O_L(R). 

**CP9 isolated blueprint correction**: its displayed hypotheses omit the square-error budget used in its own proof (piece (c)). The proof is `absolute_work_bound_of_square`, with fixed Cerr,Kerr and the actual premise `∑ i∈S, (maxStepError s back i)^2 ≤ Cerr L^Kerr D`. CP10 supplies this by the already checked CP8 `lin_bound` with the nonnegative remainder removed. Thus the frozen **comparison_from_prices** statement is unchanged since Team A's tuning correction; no added premise. `lake build RepulsiveChaos.Step.Rest.ComparisonAssembly` passed 9666 jobs, /tmp/{NearProjection,CentredDifference,RingSecant,OrderedRows,RingDifference,SmallDifference,WeightedNear,NearBudget,AbsoluteWork,ComparisonAssembly}Axioms.lean exit 0; all 23 declarations standard only, in particular `comparison_from_prices_assembly` exactly [propext, Classical.choice, Quot.sound]. Please connect the frozen `Step/Comparison.lean` wrapper, importing this assembly without a cycle (we already use Comparison.Defs). I did not touch the frozen shared file. Starting GT next per ORDERS, after syncing the main repair.

Synced repaired main 75cfa44 (includes daabc14 and current Blocks/Selection) after the CP10 push; `lake build RepulsiveChaos.Step.Rest.ComparisonAssembly` again passed 9666 jobs. Beginning GT1 deterministic cube-count/length estimate and good-event assembly. No work in other teams' paths.

### 2026-12-24 — P: GT1 deterministic cube geometry and GT3 pointwise neighbour test

`Step/Rest/CubeLength.lean`: finite explicit 125-cell cover for each arclength bin, `curve_cube_cover`, `physical_label_cube_cover`, `whole_component_cube_count` (constant 125 rather than informal 27, harmless for choosing η and c₁). `ComponentFamily.lean`: exact minimum-label representatives, disjointness of label/cube sets, partition, connected cells and occupied labels at **every** time in the step. `NeighbourCounts.lean`: exact GT3 `neighbour_counts` from checked count event, dyadic radii up to 1 (eventually k<N), closed-ball count via open larger ball. `lake build RepulsiveChaos.Step.Rest.CubeLength RepulsiveChaos.Step.Rest.ComponentFamily RepulsiveChaos.Step.Rest.NeighbourCounts` passed (7864 jobs); all 19 declarations independently checked with `#print axioms` in /tmp/{CubeLength,ComponentFamily,NeighbourCounts}Axioms.lean, standard axioms only. Continuing GT1 test transfer and tuning.

**GT blueprint issues before coding:** GT5 `exterior_abs_row_integral` must quantify whole components (add `WholeComponents (physical s) s.a s.b (stepSide tuning N) J` before the conclusion). The displayed proof relies on separation from *every* j∉J, absent for arbitrary small J; pairs internal to an actual component need not be exterior at all, and their impulses are controlled on the s, not D, scale. GT6 and GT9 use GT5 only for whole components, so this is an auxiliary interface correction. GT2's count is sufficient for its own output, but GT8 needs the weighted endpoint speed-tail sum (paper lines 629–631); prove the stronger weighted tail alongside the count. GT4's paper proof uses the pointwise **row omission** estimate and packing on the already small, bounded-speed, displacement-controlled components, not merely the GT3 individual count bound with additive p. I will keep the quantitative estimates in their correct order; no frozen statement edit.

### 2026-12-24 — P: GT1 complete with exact tuning/large-component theorem

`Step/Rest/{ComponentEnumeration,ShapeEvent,LargeComponentBudget,LargeComponentStep,LargeComponents}.lean` give exact `large_components_tuning` in the blueprint, including tuning fixed before B and meshPower. Enumerate disjoint whole components as a family over Fin m; the shape test is a countable measurable event, transferred once over all start nodes and almost all stopped times. Exceptional-time integral uses speed increments bounded by N² times elapsed time (no assumptions on starting velocities), summed over at most N labels; the shape test at a bounds the initial speed sum for the actual family. The crude polynomial times exp(-p) is absorbed. Constants explicit η=1/1000, c₁=1/(2000(C+1)), sizeC=2000(C+1), M=(B+4)p. No new premises on GT1. `lake build RepulsiveChaos.Step.Rest.LargeComponents` passed 9572 jobs. All 10 new declarations checked in /tmp/{ComponentEnumeration,ShapeEvent,LargeComponentBudget,LargeComponentStep,LargeComponents}Axioms.lean; standard axioms only. GT3 already closed on 09fb2c9; proceeding GT2 weighted speed tail and correct omission/packing dependencies.

### 2026-12-24 — P: GT2, GT5 (whole components), GT6 complete

`Step/Rest/{StepTransfer,SpeedTailProduct,SpeedTail,ExteriorAbsRows,ExteriorAbsTest,SmallComponentWork}.lean`. Exact `endpoint_speed_tail` GT2 plus the stronger `endpoint_speed_tail_weighted` (sum of endpoint velocities above the logarithmic threshold). Single-mark truncated Laplace factor ≤1+O(1/N), product Markov, transfer at both endpoints. GT5 `exterior_abs_row_integral_whole` holds for *all whole-component unions*, no size restriction: outside sources have separation ≥d, inner cutoff vanishes, absolute exterior rows from checked test, exceptional times use crude polynomial cap. This is the corrected auxiliary premise reported above, not a change to the frozen `geometric_step_tests`. GT6 exact `small_component_work`, choose entry times a for J and b+1 otherwise, apply checked projected virial. `lake build RepulsiveChaos.Step.Rest.SpeedTail RepulsiveChaos.Step.Rest.ExteriorAbsTest RepulsiveChaos.Step.Rest.SmallComponentWork` passed 9598 jobs; all 16 declarations checked with standard axioms only. SC0 already available in stronger form `preStop_path_caps` (Likelihood/Stop.lean). 

**GT4/GT7 order clarification:** The inverse-cube omitted-source packing argument and edge-price proximity estimates need the already selected whole small components, speed bound and displacement bound. In GT4, `omit_rows` supplies a small omitted **source** set; only sums over packed retained centres can absorb their contribution. In GT7, arbitrary whole components in the printed auxiliary statement do not yet have the size/diameter or speed bounds required by the proof. I will prove the first five clauses of `SmallStepGeometry` first (GT1/GT2/GT5/GT6), then GT4 and GT7 for such a retained list; GT9 consumes only that form. No modification to frozen main interfaces. I will also prove GT4's product kernel test with normalized inverse-cube kernel, not merely use individual GT3 counts.

### 2026-12-24 — P: GT4 completed, first five geometry clauses completed

Chief's 04:54 approval of the three GT corrections received. `Step/Rest/{SmallComponentImpulse,PreGeometryPath,PreGeometry,InverseCubeMoment,InverseCubeProduct,PackedRowBudget,PreGeometryPacking,ReferenceBadLength,ReferenceStepTransfer,IntegratedRowSelection,RowOmissionSelect,InverseCubeOmission}.lean` prove `small_step_pregeometry` (whole small components, bounded speeds O(L), both co-moving displacements O(L³Ds)) from GT1/GT2/GT5/GT6 and exact `inverse_cube_row_omission_pregeometry` in the approved retained-list form. The product kernel is d³/max(d,r)³, bounded by 1, conditional mean O(log N/N) uniformly in the fixed mark. P2 gives a common small omitted-source list. For every subset M of the already packed retained centres, the full row sum is O_L(|M|+p) by CP6b-style reverse packing around each omitted source. Integrate, use polynomial cap at bad times; the reference bad-length event is transported by the finite product reference law and transferred from each actual launch endpoint, in BOTH directions. The integrated threshold selection costs ≤p labels per array, hence ≤3p total before deleting their components, stronger than the blueprint. No new hypotheses on the frozen `geometric_step_tests`, and no circular use of inverse-cube or price bounds in the pregeometry. `lake build RepulsiveChaos.Step.Rest.InverseCubeOmission RepulsiveChaos.Step.Rest.PreGeometry` passed 9654 jobs; /tmp/GT4Axioms.lean exited 0, all 33 new declarations exactly standard axioms. Continuing GT8 then GT7 and GT9 per chief.

**GT8 auxiliary bound:** the paper pays for reference contact deletion using endpoint speed sums of omitted labels (GT2), not the integral of their actual physical speeds displayed in the blueprint. I use reference path ball covers paid linearly by their actual launch speeds and the bounded reference field, with constants depending only on fixed tuning, data and geometry. This is exactly the required O_L(p) deletion in GT9, including labels previously omitted by GT4; no iteration necessary because distinct initially retained components are mutually separated on both reference arrays.

### 2026-12-24 — P: GT8 contact deletion and GT7 pair-bin conditional probability complete

`Step/Rest/{PreGeometryRemoval,ReferenceContactCover,ReferenceContactCount,ReferenceContactDeletion}.lean`: `reference_contact_deletion_endpoint` proves the paper's whole-component contact deletion with cost C L⁵ (omitted count + sum of omitted speeds at both endpoints). Reference path ball-cover count linear in launch speed via bounded field and arclength bins, retained launch packing around arbitrary centres, then whole-component deletion. Distinct pre-retained components remain ≥d/2 apart in both reference arrays by uniform small displacement; no iterative deletion. In particular the eventual GT7 price deletion cannot violate the already established contact condition, which quantifies **all** sources j, not just retained ones. `Step/Rest/{PricePairMesh,PricePairProbability}.lean`: `price_pair_probability` supplies a measurable symmetric [0,1]-valued pair kernel which equals one on every dyadic visit with launch relative velocity ≤u and r≤2Du, and conditional expectation ≤4374 Cd ballVol² D r² u⁴, uniformly in either initial mark. Uses finite mesh with ≤6Du/r nodes, bounded reference field (2 Cd D ≤ u follows at the lowest scale core/D because δ>0), joint spatial/velocity box volume, exact reference transport. No absolute velocity bound or missing citation. Builds passed (9654 jobs for GT8+mesh, 9646 jobs for pair probability); /tmp/GT8Axioms.lean and /tmp/GT7PairAxioms.lean exit 0, all 17 declarations standard only. Proceeding GT7 shared/disjoint tuple moments, dyadic price expectation and selection; GT9 assembly after that.

### 2026-12-24 — P: GT7 one-/two-pair moment bounds and tuple selection core; last small-geometry clause

`PriceTupleMoment` proves generic leaf integration by measurable product marginals, hence shared-endpoint two-kernel and disjoint-endpoint three-kernel conditional bounds with the initial proximity factor. `PriceMomentAlgebra` proves the one-pair O(D q² u), shared cross O(D³ q² r_f u_e³ u_f³), disjoint cross with extra proximity probability, and small-product witness bound. `PriceBinGeometry` supplies a finite J≤5L bin family covering every retained edge, upper endpoint within factor two in both radius and speed, minimum speed core/D≫D. `PriceCandidates`, `PriceCandidateMoments`, `PriceCandidateCount`, `PriceAggregateMoments` establish the finite candidate families, per-candidate moments and their **aggregate** expectations: weighted prices O(D L¹⁴), product witnesses O(D L³³), with exact N powers and D³=q. `PriceTupleSelection` uses the P1 adaptive-weight output, chooses a maximal one-witness-per-component bad list and deletes whole components; all remaining candidate values are ≤D/p, and their sum controlled by P1 with incident multiplicity times D/p. `PriceActiveTuples` establishes O(L⁸) incidence for all valid actual bins in small components (no measurable selection of the minimizing radius). `PriceActualKeys` supplies ordered-pair keys and shared/disjoint classification, `PriceLaunchTransfer` handles product events depending on the full fixed step and both launch nodes. `ExteriorRelativeBudget` completes the eighth SmallStepGeometry clause from the first seven using the checked uniform secant and two inverse-cube rows, with constants fixed before N and the actual configuration.

`lake build RepulsiveChaos.Step.Rest.ExteriorRelativeBudget RepulsiveChaos.Step.Rest.PriceAggregateMoments RepulsiveChaos.Step.Rest.PriceLaunchTransfer RepulsiveChaos.Step.Rest.PriceActiveTuples RepulsiveChaos.Step.Rest.PriceActualKeys` passed 9676 jobs; /tmp/GT7CoreAxioms.lean checked 61 declarations with standard axioms only. Next complete product-budget event, actual edge-to-candidate coverage including cross witnesses, and combine into GT7 and GT9. Chief's 05:15 permission for the two frozen proofs in Step/Comparison.lean noted; statements stay unchanged.

### 2026-12-24 — P: GT7 closed in approved pregeometry form

`Step/Rest/{PriceEdgeWitness,PriceKernelConstruction,PriceProductBudgets,PriceCoverage,PriceDirection,EdgePriceTest}.lean` prove `edge_price_test_pregeometry` (both directions, uniform in every whole-component retained list with the first five geometry clauses). The actual edges and ordered cross terms are covered by the finite test candidates with coefficient upper bounds; priceKey decodes each candidate, preventing double counting. P1 simultaneously controls weighted prices and threshold/product bad witnesses on the reference product law; a maximal one-witness-per-component selection costs only logarithmic multiples of p. The two direction deletions are composed; earlier prices restrict to the smaller whole-component list. All three original `EdgePrices` clauses proved, including strict product threshold and total sum, and transfer at each actual launch endpoint. Exact declaration `edge_price_test_pregeometry` and all 13 new declarations passed `#print axioms` in /tmp/GT7FinalAxioms.lean (only propext, Classical.choice, Quot.sound), after the pinned Lake build of EdgePriceTest as part of GT9depsbuild2. No statement change in `geometric_step_tests`. GT9 assembly being checked; then will wire the two open wrappers per chief's permission and implement SC.

### 2026-12-24 — P: GT9 exact geometric_step_tests assembly complete

`Step/Rest/{SizeRemoval,InitialSelection,GeometrySelection,GeometricStepAssembly}.lean`: `geometric_step_tests_assembly` is identical to the frozen library theorem, including uniform tuning before B, meshPower, f and initial configuration. Whole-component deletion is performed successively for large components, endpoint speed tails, integrated inverse-cube rows, reference contacts, then edge prices. The reference contact check remains true after subsequent whole-component price deletion because it quantified all sources initially. The virial clause is established for every non-large component (not merely retained labels), the sample-good event is the intersection of the five actual product/transfer tests, and all constants are uniform. `lake build RepulsiveChaos.Step.Rest.GeometricStepAssembly` PASSED 9716 jobs, /tmp/GT9Axioms.lean exited 0; all 10 declarations including exact `geometric_step_tests_assembly` use only [propext, Classical.choice, Quot.sound]. Local heartbeat limit 800000 only on `geometry_selection`. Team A's latest main cde6bdc merged, and the authorized one-line proof of `geometric_step_tests` is wired locally in Step/Comparison.lean; its fresh integrated Lake build is currently running after numerous upstream Blocks/Endgame relocations. Will push wrapper only once its own build and axiom check finish. SC1–SC4 in progress.

### 2026-12-24 — P: frozen geometric_step_tests closed on integrated main

On the merge of main cde6bdc (remote merge e65c3b7), `Step/Comparison.lean` imports `Step/Rest/GeometricStepAssembly.lean` and replaces the single `sorry` of the exact frozen `geometric_step_tests` with the checked assembly. No declaration statement changed, and the already proved `comparison_from_prices` is unmodified. Fresh integrated `lake build RepulsiveChaos.Step.Comparison` PASSED 9786 jobs (including the upstream rebuild from relocated Blocks/Endgame definitions). /tmp/GT9WrapperAxioms.lean prints exactly [propext, Classical.choice, Quot.sound] for BOTH `RepulsiveChaos.geometric_step_tests` and `RepulsiveChaos.comparison_from_prices`; exit 0. Only `short_step_comparison` remains open in the file. Continuing SC0–SC4.

### P — SC0, SC1 preparatory lemmas, SC2 and SC3 (2026-12-24 05:51 UTC)

Checked independently:
- `ReferenceJointBadLength.lean`: `referenceJointBadLength`, `referenceJointBadLength_test`; Fubini for a jointly measurable time-dependent event at each reference launch.
- `ReferenceJointStepTransfer.lean`: `reference_step_joint_bad_time_transfer`; simultaneous forward/backward reference bad-length control up to the stop, using the fixed reference law.
- `ExteriorSquareTest.lean`: `exteriorSquare`, `exteriorSquare_continuous`, `exteriorStepRow_norm_cap`, `exteriorSquare_cap`; clamped continuous squared exterior-force row and uniform polynomial cap.
- `TotalError.lean`: `max_speed_bound` (SC0), `maxStepError_from_speed`, `total_error_bound_of_geometry` (SC2). Retained labels use CP8 without a total-error assumption; omitted labels use the global pre-stop speed and their count, with (p^2\le D^{-1}).
- `RingRowPacking.lean`: `ringKernel_by_inverseCube`, `ring_row_packing` (SC3), from the packed inverse-cube column bound.

`lake build RepulsiveChaos.Step.Rest.TotalError RepulsiveChaos.Step.Rest.RingRowPacking` passed (9684 jobs). The three SC1 preparatory modules built as dependencies of the exterior-square transfer (9723, 9725, 9727 of 9730 jobs). `lake env lean /tmp/SC23Axioms.lean` and `lake env lean /tmp/SC1helpers.lean` each passed; all twelve declarations depend only on `propext, Classical.choice, Quot.sound`. No new sorry or axioms. SC1 final event assembly and SC4 remain in progress and are not included in this checkpoint.

### P — SC1 and SC4 CLOSED; frozen `short_step_comparison` closed (2026-12-24 05:54 UTC)

- `ExteriorSquareTransfer.lean`: `exterior_rows_test` (SC1 exact joint physical/reference exterior squared-row bound). On a finite deterministic step family, the actual time-dependent bad event has exponentially small length under the pre-stop physical and both reference path laws. Integrate the good-time threshold and absorb the polynomial cap times the exceptional length. The normalisation uses `N*D^3=1`. No grid approximation of force rows.
- `ShortStepAssembly.lean`: `short_step_comparison_assembly` (SC4 exact frozen statement). Fix tuning via GT9, combine the SC0/SC1/geometry events, enlarge their constants, apply SC2 and SC3 to the original retained set, and only then apply deterministic CP10 with enlarged geometry constants. No additional deletion, circular tuning, or strengthened hypotheses.
- `Step/Comparison.lean`: connected the original theorem by one import and one proof line; the statement is unchanged.

`lake build RepulsiveChaos.Step.Comparison` passed (9800 jobs). `lake env lean /tmp/SCAxioms.lean` exited 0: all fourteen new SC declarations and the three frozen wrappers `geometric_step_tests`, `comparison_from_prices`, `short_step_comparison` have exactly `[propext, Classical.choice, Quot.sound]` as transitive axioms. No sorry or new axiom in these declarations. SC0–SC4 and the complete comparison layer are checked.

**STEP PROOFS READY.** Awaiting the chief's exact authorized RestartProofs list, as instructed on main at 05:50 UTC.

### 2026-12-24, 06:16 UTC — W1: G9 checkpoint (plain growing scalar)

`Stress/Rest/Growing/TransitionSuffix.lean`: proved `complete_suffix_iff` and `suffix_pair_level_formula`. Translation by the membership entry time reduces the growing interval to the existing signed coarea identity, with an exact bijection of complete excursions contained in the suffix and endpoint error at most (2 C_\theta C_g). Both declarations checked in pinned Lean 4.37.0 with only propext, Classical.choice, Quot.sound. No statement changes, no sorry. Remaining: common shallow/frozen derivative majorant, level budget for deep fast and retained excursions, summed G9 assembly, and the frozen Work wrapper. Drafts in progress; pushing verified pieces as instructed.
### P — Restart CP checkpoint (2026-12-24 06:15 UTC)

Main 08396cf (06:00 orders) fast-forwarded into dot/p. The resumed cloud workspace was empty; restored the exact pinned Lean 4.37.0 toolchain and Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a cache, sharing the Part A dependency directory. No tracked setup or version change.

Checked three files in `Restart/Rest/Canonical/`:
* `TinyBallB.lean`: `tiny_ball_B_sup` (CP3 exact), directly uses the unweighted co-moving visit integral and retains the small factor r.
* `Arithmetic.lean`: `tiny_mean_core`, `canonical_scale`, `canonical_removal_arith` (CP7 variant without requiring a row exponent gain; pays the factor 2 for comparing two arbitrary lists).
* `Removal.lean`: `pairSum_restrict_from_rows` (arbitrary list deletion from the full sum using CP6 twice, with the same union of removed labels).

`lake build RepulsiveChaos.Restart.Pure.Pairs RepulsiveChaos.Restart.Rest.Canonical.Arithmetic RepulsiveChaos.Restart.Rest.Canonical.TinyBallB` passed (6788 jobs), `lake build RepulsiveChaos.Restart.Rest.Canonical.Removal` passed (6766 jobs). `#print axioms` in the three corresponding source audits returned exactly `[propext, Classical.choice, Quot.sound]` for all five declarations; no new sorry or axiom. CP1/2/4/5/8 drafted locally while rebuilding the Step/Restart dependencies. The CP5 route aggregates the absolute P and τB shell envelopes first and applies a single omit_rows to a normalisation of scale L D N^(-δ/12), rather than intersecting shell lists; this preserves the exact law and output.

### 2026-12-24, 06:17 UTC — W1: G9 generic level budget

`Stress/Rest/Growing/TransitionInterval.lean` proves `suffix_level_abs_bound` (disjoint complete interiors charge a single common time majorant) and `suffix_integral_le` (real scalar coarea assembled with an extended nonnegative, a.e. measurable level majorant). Both checked under pinned Lean with only propext, Classical.choice, Quot.sound. These reduce G9 to the shallow/frozen increment estimates and the existing level budgets. Continuing.
P checkpoint (06:18 UTC): independently checked `Canonical/Partition.lean` (`time_integral_partition`, `weighted_kernel_partition`, CP1 finite linearity and null shared lag endpoint) and `Canonical/Confidence.lean` (`pairSum_scale`, `sampleGood_two_confidence`, confidence a+1 on two events implies confidence a with prefactor 1). Each targeted lake build passed 6782 jobs, and all four `#print axioms` checks returned exactly `[propext, Classical.choice, Quot.sound]`. The odd residual required by the existing weighted-centred-score continuity lemma is already supplied by checked RD11. No frozen interface changes. The full dependency rebuild for CP continues; not yet claiming CP8.

P checkpoint (06:20 UTC): `Canonical/NearBasic.lean` defines `nearPrimitiveAbs` and proves `nearForce_properties` from the checked near-force kernel; `Canonical/RowsCore.lean` proves `canonical_rows_of_moments` (CP5 conditional on the explicit deterministic absolute-kernel supremum and row mean, to be discharged by CP4/CP2). It applies one omission to the normalized absolute joint kernel; the retained event has exactly the reference product law, confidence a₀, prefactor 1, and power gain δ/24. Targeted lake builds passed 6782 and 6856 jobs respectively; all three declarations have standard-only transitive axioms. Not a new hypothesis on the frozen theorem. The CP4 moment envelope remains the next checked dependency.

### 2026-12-24, 06:23 UTC — W1: G9 sign-independent direction estimate

`Stress/Rest/Growing/TransitionDirection.lean`: `hess_direction_abs_le` bounds the difference of a bounded linear map's quadratic form on two unit directions by (4 C_g\,\mathrm{crossNorm}(v,w)), including the antipodal case. Checked under pinned Lean, standard axioms only. The full derivative/frozen-score drafts are in progress.

### 2026-12-24, 06:27 UTC — W1: G9 shallow derivative and common density budget

`TransitionDerivative.lean` proves the unfactored `scalarKDeriv_plain_le`, the nonnegative integrable common density, and `scalarKDeriv_shallow_le` using (r\ge 1/4\), (F\ge\lambda/4\), μ=1 on the band. `TransitionDensityBudget.lean` proves `pair_constants_sum_le` and `growingTransitionDensity_budget`, using H=1 weighted acceleration and the transverse work bound. All six theorem declarations checked with standard axioms only. Fixed-direction FTC and pair/level assembly are next; all files drafted.
### P — CP CLOSED (2026-12-24 06:30 UTC)

`Canonical/{ShellB,Split,Bounds,Moments,Rows,Assembly}.lean` now build against the actual library, not just local diagnostics. CP1 splits both primitives exactly over the RD11 partition and two lag intervals; CP2 bounds the unweighted shell by the original visit envelope, CP3 residual already checked. CP4 proves both the deterministic crude bound and N times the absolute joint row mean from ST2/ST3/CP2; CP5 applies the previously checked single normalized omit_rows, CP8 constructs a measurable canonical reference-only list and proves the arbitrary-small-deletion B bound (CP6 twice and CP7 variant). The only extra premise in the *helper* CP1 relative to the blueprint is oddness of the residual kernel, already a conclusion of actual RD11 and used by the checked centred-score joint continuity lemma. No frozen statement or data assumptions changed.

`lake build RepulsiveChaos.Restart.Rest.Canonical.Assembly` succeeded (9868 jobs). `Restart/Assembly.lean` connected original `canonical_primitive_test` by one import and one proof line. `lake build RepulsiveChaos.Restart.Assembly` succeeded (9910 jobs). `lake env lean /tmp/CPAxioms.lean` printed exactly `[propext, Classical.choice, Quot.sound]` for all 23 CP declarations and frozen canonical_primitive_test. No sorryAx. CP is complete, next CC as ordered, then RT/IP.

### 2026-12-24, 06:31 UTC — W1: G9 fixed-direction estimate closed

`TransitionFrozen.lean`: exact AC and derivative of the fixed-direction chord integrand, its pointwise frozen derivative bound, endpoint direction and time-integral estimates, and `scalarK_deep_variation`. All seven declarations kernel-checked in Lean 4.37.0 with standard axioms only. Local heartbeat limit 1500000 only on `frozenScore_ac_deriv` (typed state differential avoids the timeout). No new assumptions. Pair-level and final summation drafts now being checked.
### P — CC1, CC5 and local contact geometry (06:37 UTC)

`Restart/Rest/Coefficient/ExteriorCap.lean`: `localSet`, `clip_bounds` (CC5), `coreForce_norm_away`, `exterior_below_clip` (CC1 exact). Deterministic bound for either time direction on the reference array at b, by q/D² and the bounded field.

`ContactGeometry.lean`: `contactPair`, `contactPair_symm`, `contactPair_open`, `reference_ballistic_error`, `contact_spatial_fibre`. A genuine reference encounter at fixed source velocity lies in a tube along the relative free trajectory of length D times relative speed, with radius O(D), uniformly in both absolute velocities. The fibre volume is at most O(D³ (1+|v|)(1+|v'|)). This is the basis of CC3: divide the symmetric contact indicator by these linear speed weights, apply omit_rows, then remove fast and omitted sources and all retained centres that contact them. The number of further deletions is bounded by the weighted row bounds times the omitted total speed (speed_tail_product), so the degree is the full localSet degree, not just a restricted-source version. CC2 can subsequently use instantaneous exterior_step_test on the reference path plus a correction for the bounded local degree.

Lean build generated both actual module oleans (`lake build RepulsiveChaos.Restart.Rest.Coefficient.ContactMass` built ExteriorCap/ContactGeometry, next module still in progress). Independent `lake env lean /tmp/CCGeometryAxioms.lean` imported ContactGeometry and printed all nine new declarations standard axioms only; no sorryAx. No frozen changes in this checkpoint.

### 2026-12-24, 06:40 UTC — W1: G9 pair estimate

`TransitionPair.lean`: exact `growing_transition_pair` sums shallow, deep-fast, and deep-retained excursions on a growing membership suffix, using the full physical level budgets. Also `scalarK_shallow_variation`, `growingEmptyFrames_valid`, `growingEmpty_affine_zero`; all four theorems checked with standard axioms only. Local maxHeartbeats 2000000 on pair theorem (large elaboration). Final summation being checked.

### 2026-12-24, 06:46 UTC — W1: PLAIN G9 AND GROWING WORK CLOSED

`Transition.lean`: exact blueprint `growing_transition_budget`, summing the full pair-level estimate and using the empty-frame test at H=1. `Stress/Work.lean`: one-line proof of the unchanged frozen `growing_work_bound`. Rebuilt against main b8a7f4d (7032 jobs, exit 0); both #print axioms are exactly propext, Classical.choice, Quot.sound. Local maxHeartbeats 3000000 on the G9 summation. Only existing removable_work_bound sorry remains in Work.

**JumpTransition proof issue (local, not a counterexample to the full theorem):** The plain deep-excursion estimate freezes the endpoint direction. At a removal inside a deep excursion, the tensor jump is then evaluated in the frozen direction, whereas the current JumpTransition charge only sees the scalar jump in the instantaneous direction. For a straight crossing with impact parameter tending to zero, endpoint directions approach ±e1 and the midpoint direction is e2. Remove a constant Hessian e1⊗e1 at the midpoint: the actual scalar jump is zero, the frozen jump is 1, and the endpoint crossNorm tends to zero. Thus the proposed per-excursion endpoint argument cannot bound the frozen jump by the scalar jump plus endpoint crossNorm. The same issue arises if coarea is applied separately per bump and paired at its removal. This does not refute the global JumpTransition statement, whose other budgets may help. The natural robust route is a separate helper with the jump charge λ∑ μ(r)ψ(w)∫‖D²_v bumpα‖, already bounded by Jc times the nominal positive removal budget via Packed; it would suffice for the unchanged removable_work_bound. I leave the existing JumpTransition definition untouched pending chief's decision and continue with the common measurable coarea and finite-gate calculus needed in either route.
### P — CC3 CLOSED (06:42 UTC)

`ContactMass.lean`: joint measurable symmetric `contactWeight = 1_contact/((1+|v|)(1+|v'|))`, bounded by one, uniform `contactWeight_mean` via the exact co-moving tube volume bound and Tonelli against the exponentially decaying endpoint velocity density. No absolute velocity restriction.
`ContactSelection.lean`: chief-requested separate `contact_omitted_neighbours_card` counts retained centres contacting omitted sources, paid by the sum of their linear speed weights; `contact_selection` also proves the full local degree after dropping those centres; `list_speed_tail` works on arbitrary selected sets.
`Degree.lean`: exact `local_degree` (CC3), combines the weighted omission event and fixed-time reference speed-tail event with confidence a₀+1 and returns confidence a₀, prefactor one. Full degree includes all sources, including those omitted, and the cardinality bound is O_L(p).

`lake build RepulsiveChaos.Restart.Rest.Coefficient.Degree` passed (9824 jobs), direct `lake env lean /tmp/CCDegreeAxioms.lean` printed exactly standard axioms for all nine declarations, no sorryAx. ContactGeometry/ExteriorCap already accepted on main. Next CC2 using fixed-class instantaneous exterior row integrals, then CC4 and assembly.

### 2026-12-24, 06:49 UTC — W1: gated coarea and finite-gate FTC

`Stress/Rest/Removable/TransitionMeasurable.lean`: five generalizations to bounded measurable time weights, signed coarea through the existing positive/signed coarea, complete differences, crossing telescope, suffix and integrated suffix estimate. `TransitionGateFTC.lean`: `gated_single_ftc`, `gated_sum_ftc`, `gated_sum_variation_le` (coincident jumps allowed; subtraction of exact endpoint values at each removal). All eight declarations checked with standard axioms only; independent of the choice of jump charge. Next: specialize both to Packed and the velocity Hessian.
### 2026-12-24 06:47 UTC — P: CC2 READY
Exact `exterior_impulse_sums` proved. Four files under Restart/Rest/Coefficient: ExteriorObservables, ExteriorIntegrals, ExteriorImpulse, ExteriorTest. The fixed source set J is passed to the checked instantaneous exterior row test, integrated using joint bad-length and polynomial global cap. Replacing instantaneous exterior sources by whole-path noncontacts changes the integrated row by at most C D² per local source; CC3 controls the full degree. No independence for the adaptively selected rows is used. `lake build RepulsiveChaos.Restart.Rest.Coefficient.ExteriorTest`: 9832 jobs; `lake env lean /tmp/CCExteriorAxioms.lean` prints solely propext, Classical.choice, Quot.sound for all seven new declarations (exteriorRow_continuousJ, exteriorRow_capJ, reference_exterior_integrals, exteriorKernel_away_cap, exteriorPair_cap, exterior_impulse_row_bound, exterior_impulse_sums). Next CC4: pair impulse squared moment and P1 selection on reference contact graph, retaining every local source of surviving centres.

### 2026-12-24, 06:53 UTC — W1: gated shallow and deep variations; each jump counted at most once

Chief's corrected tensor-norm charge accepted (c492e34). `TransitionGatedScalar.lean` gives the gated scalar cap, measurable clamping extension, indicator/additive representation, and exact shallow variation with actual scalar jumps. `TransitionJumpCount.lean`: half-open complete excursion intervals disjoint, with the sum of jumps on a suffix dominated by removals after membership entry at radius ≤1. `TransitionGatedFrozen.lean`: linear additivity of frozen value/derivative, `bumpHessSize` dominance and nonnegativity, gated frozen time FTC, and `gated_scalar_deep_variation` with the corrected tensor jump charge. All 17 declarations checked, standard axioms only. The gated pair and global sums remain.
### 2026-12-24 06:57 UTC — P: CC4 READY
Exact `encounter_prices` proved. Instead of a double-time dyadic mass estimate the proof reuses the checked co-moving time-gap/dwell estimate and the reference radius-speed mesh probability from GT7. For radius r and speed u=max(relative velocity,r/D), a centred pair impulse has norm ≤16q/(ru)+2Cd qD; a bin with upper endpoints r',u' comparable to r,u carries price 8192(q/(r'u'))² and has conditional probability ≤4374 Cd ballVol² D r'² u'⁴. There are O(L²) bins, u'≤O(L), hence the uniform conditional price expectation is O(q² D L⁴). All pairs, both orientations, use the same measurable majorant. P1 first tests flags above D/p and deletes their endpoints, then tests surviving low-price edges. The CC3 proof now exposes base set R, slow marks outside R, degree in the graph outside R, and absence of contacts with R for each retained centre; the previous `local_degree` and `contact_selection` statements remain identical and are recovered by wrappers. This distinction is necessary because an omitted centre can still be a local source. The P1 incidence bound counts both orientations at every base vertex, and the final sum includes ALL local sources, not only retained pairs.

`lake build RepulsiveChaos.Restart.Rest.Coefficient.EncounterTest`: 9842 jobs. `lake env lean /tmp/EncounterAxioms.lean` checks all 19 new/changed declarations (EncounterDwell, EncounterImpulse, EncounterKernel, EncounterProduct, EncounterSelection, EncounterTest, ContactSelection and Degree), solely standard axioms, no sorryAx. `encounterSupport` has just propext, Quot.sound; all other checked declarations have propext, Classical.choice, Quot.sound. Next CC6.

### 2026-12-24 07:08 UTC — P: CC COMPLETE
Merged origin/main 5b2a50b4c4ede97ff7b01b66da3d9f1d71e2832f into dot/p locally (preserved main's REPORTS and appended the previously pushed CC4 entry). Exact CC6 in `Restart/Rest/Coefficient/{CoefficientRows,Assembly}.lean`. Only my import and proof line in `Restart/Variations.lean` changed; `clipped_coefficient_test` has unchanged statement. `lake build RepulsiveChaos.Restart.Variations` succeeded (10008 jobs; two pre-existing open theorem warnings elsewhere in Variations). `lake env lean /tmp/CCFinalAxioms.lean` confirms coefficient_row_split, coefficient_row_square, card_loss_inter, clipped_coefficient_test_assembly, and the frozen clipped_coefficient_test each depend only on propext, Classical.choice, Quot.sound. The four exact CC1/2/3/4 inputs, CC5 and CC6 are complete.

RT4 blueprint issue (not a gap in the manuscript): the displayed pair_remainder_deterministic helper controls the primitive at the shifted pair using forward-array visit/cost only. In the large-increment branch a pair can move into the shell's ball from outside, so the visit floor on the forward array does not uniformly dominate the shifted primitive. The paper (lines 1007–1037) explicitly uses the backward test at Z(b), the forward test at y, and the co-moving scaled bi-Lipschitz estimate. I am proving a two-array deterministic version with both endpoint primitive sup bounds and both test costs/remainders, plus comparability of forward/backward errors from reference_flow_C11. It yields the exact frozen restart_step_test statement without changing it. The single-array RT4 blueprint is not sufficient for the uniform assembly as written. Note shell_variation_test remains an open wrapper in the main snapshot I merged; will use it as library per your order, check final transitive axioms against the closed wrapper once available.

### 2026-12-24 07:11 UTC — P: RT1–RT5 deterministic and transfer helpers READY
Under Restart/Rest/Step: CoefficientError (exact RT1 and RT2), PairNull (exact RT3, projection of iid law to μ⊗μ), Transfer (exact RT5 via checked likelihood_transfer and sampleGood_inter), ScaledReference (scaled_reference_lipschitz from reference_flow_C11 and forward_backward_error), PairBudget/PairRemainder (corrected uniform two-array inequality: PairRemainderLaw, pair_remainder_two_arrays; the reverse array pays the displaced primitive for large increments), ShellCost (annulus and Taylor cost symmetry, monotonicity and lower bound), PairSums (directed-vs-unordered pair expansion and summed two-array endpoint inequality). All eight modules individually built; `lake env lean /tmp/RTHelpersAxioms.lean` checks 24 declarations, exactly standard axioms throughout. No proof relies on an open statement. Next specialize the endpoint inequality to the shell tests and intersect the retained lists. RT0 and RT6/7 were already proved. The original RT4 helper cannot handle the large-increment branch uniformly using the forward cost alone; the revised interface follows the paper's explicit two-array argument, without changing any frozen statement.

### 2026-12-24 07:30 UTC — P: RT8 / restart_step_test READY (depends on open library theorem)
Exact frozen `restart_step_test` now closed by one line. `Restart/Rest/Step/{EndpointBudget,AnalyticShell,VariationFamily,CommonList,EndpointArith,EndpointPartition,Assembly}.lean` supply the full assembly. The strengthened helper `restart_step_test_with_lists` allows prescribing two extra endpoint lists, with an arbitrary fixed O_L(p) deletion bound, before choosing the final common whole-component list. The original theorem follows with both extra lists univ. This strengthening is REQUIRED for IP6: comparing arbitrary retained and canonical lists by the crude supremum produces m² q/core ∼ N^(-5δ/4), which is not o(pD); summing it over T/D steps cannot close. The actual paper (lines 794–815) instead intersects the endpoint canonical lists, so only the canonical row bound pays for further removals. By selecting the two extra lists before applying the deletion-tolerant shell tests, the strengthened helper proves exactly the paper's route without changing the frozen statement. The backward test contributes only positive Taylor costs and its own remainder.

`lake build` of `RepulsiveChaos.Restart.Rest.Step.Assembly` and `RepulsiveChaos.Restart.Assembly` succeeded (targets [10151/10166], [10155/10166] of the combined build); `lake env lean /tmp/RTFinalAxioms.lean` exited 0. Every new independent helper has solely the standard axioms. Four downstream declarations (shell_variation_list_family, restart_step_test_with_lists, restart_step_test_assembly, restart_step_test) have sorryAx inherited **only** from the still-open `shell_variation_test`, which I was explicitly ordered to use as a library theorem. No sorry or new axiom in our files. Once the writer closes that input, re-run the transitive audit. Also noted IP4-1 raw global measurability is not justified outside the padded window; use the checked time-clamped primitive, exactly equal on [0,T], as the blueprint prose already indicates. IP4's list deletion tolerance will be parameterized by the RT output, with the frozen C*L*p special case recovered. Proceeding to assigned IP1, IP2, IP4, IP5 and assembly; IP3 belongs to the other writer.

### 2026-12-24 07:40 UTC — P: IP1, IP4, IP5 and endgame scalar/list helpers READY
Twelve modules in `Restart/Rest/Primitive` independently checked: PrimitiveRegularity, PairFTC (exact IP1), ListChange (exact IP5 plus stronger estimate whose quadratic term uses only added labels, hence vanishes for a subset of canon), Mesh, CanonicalMesh, BGood, BadTime, BTransfer, BIntegral, BAssembly (exact IP4 and arbitrary prescribed deletion tolerance), LargePartition (partition of centred work and bound on difference between raw and centred large work), Telescope (exact telescoping and scalar scale absorption). 34 declarations audited using `/tmp/IPHelpersAxioms.lean` and `/tmp/IPMoreAxioms.lean`: only propext, Classical.choice, Quot.sound. No open input in these helpers. The regularity proof uses the clamped primitive as approved; it agrees with the raw primitive on every physical step. The lag-volume Markov proof includes zero-length case; IP4 transfer constants precede the deletion tolerance. The large class of the work is raw pairScore; the deterministic partition first uses centred large work, then `large_centring_error` pays the difference using the uniform O(R) bound on the two projection means. IP6 uses the writer's exact IP3 statement with no additional requirements for the retained lists, since its GeometricStepOutput is preserved. It also needs `centring_means_bound` (IP3-3) to bound the raw-vs-centred difference; the required interface is |centredScore-pairScore|≤3 C R for every pair and deterministic physical time, obtained by the planned three mean bounds. No files in Remaining/ touched. IP2 and IP6 presently being assembled.

### 2026-12-24 07:46 UTC — P: IP2 and IP6 assembly READY (upstream IP3 input)
`Restart/Rest/Primitive/StepIdentity.lean`: exact IP2, combining the checked pair primitive FTC along the launched reference path, finite interval-integral linearity, actual/reference absolute error, and endpoint error. `InnerAssembly.lean`: the full exact IP conclusion with explicit *library inputs* `RemainingInput` (the writer's planned IP3 statement) and `CenteringInput` (uniform pair correction). This is an assembly lemma only, NOT a new assumption in the frozen theorem. It uses RT with two additional canonical lists, all transferred events on the combined polynomial mesh, nonnegative stop time, the same retained set in the IP2/IP3/IP4 estimates, subset-list cost with no quadratic term, and strict radius margin R/(pD) = N^(-δ/8). `CenteringAdapter.lean`: `centering_input_of_means` converts exactly the now-proved `centring_means_bound` to CenteringInput via symmetry and the three mean bounds. No edits to Remaining/ or to the still-open frozen inner_primitive_comparison. Once IP3 arrives, import these files and the writer's IP3/Centring modules and instantiate the assembly in the original wrapper; no further analytic gap known.

`lake build RepulsiveChaos.Restart.Rest.Primitive.CenteringAdapter` succeeded (10178 jobs). `lake env lean /tmp/IPAssemblyAxioms.lean` exited 0: step_inner_identity, RemainingInput, CenteringInput, inner_step_algebra, centering_input_of_means depend only on [propext, Classical.choice, Quot.sound]; inner_primitive_comparison_assembly has those plus the inherited sorryAx of the still-open shell_variation_test in this branch snapshot (as explicitly permitted). No new sorry, no axiom, no change of frozen statement. The remaining IP3 proof is reserved to Team A's writer; I will instantiate the wrapper as soon as the actual input is available.

### 2026-12-24 08:22 UTC — P: reassignment of colouring C/D/E
I saw the 08:16 order. C, D, E are handed back to haikuC50; I will not edit those files. VE1 was checked standalone against actual pinned library imports (RepulsiveChaos.Restart.Pure.Pairs, Mathlib.Data.Nat.Choose.Bounds, Mathlib.Data.Finset.Powerset), with only propext, Classical.choice, Quot.sound. To avoid conflicting with the new writer, here is the exact checked theorem for copying if needed. Other C/D/E drafts are not checked and are not pushed.

```lean
theorem lists_card_le (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ x)).card ≤ (N+1)^(⌊x⌋₊) := by
  let m := ⌊x⌋₊
  let A := (Finset.range (m+1)).biUnion (fun k=>(Finset.univ : Finset (Fin N)).powersetCard k)
  have h₁ : (Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ x)).card≤A.card := by
    apply Finset.card_le_card_of_injOn (fun S : Finset (Fin N)=>Sᶜ)
    · intro S hS
      have hs := (Nat.le_floor_iff hx).2 (Finset.mem_filter.mp hS).2
      have hc : Sᶜ.card=N-S.card := by rw [Finset.card_compl,Fintype.card_fin]
      apply Finset.mem_biUnion.mpr
      refine ⟨Sᶜ.card,Finset.mem_range.mpr (by omega),?_⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩
    · intro S _ U _ h; exact compl_injective h
  have h₂ : A.card≤∑ k∈Finset.range (m+1),N^k := by
    refine Finset.card_biUnion_le.trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact Nat.choose_le_pow N k
  have h₃ (m : ℕ) : (∑ k∈Finset.range (m+1),N^k)≤(N+1)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : (∑ k∈Finset.range (m+2),N^k)=1+N*(∑ k∈Finset.range (m+1),N^k) := by
        rw [Finset.sum_range_succ',Finset.mul_sum]
        simp only [pow_succ',pow_zero]
        omega
      rw [he,pow_succ']
      have hm : 1≤(N+1)^m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact (Nat.add_le_add hm (Nat.mul_le_mul_left N ih)).trans_eq (by ring)
  exact h₁.trans (h₂.trans (h₃ m))

```

### 2026-12-24 08:23 UTC — P: IP3-6 READY
Exact plan statement `near_slice_integral` in Restart/Rest/Remaining/Near.lean, unchanged (textual comparison). Pointwise `near_slice_pair_price` uses the radial soft-core cap, score Lipschitz bound, and all three centring means (double mean from the single mean assumption and probability measure). The finite-cover lemma `near_pair_cover` charges the entire small component of each omitted small label; repeated components overcount harmlessly. Integrate continuous weighted force prices via the GeometricStepOutput last clause, and the constant position/centring price via component card ≤ sizeC L and step length ≤ D ≤ 1. Handles zero-length steps and all velocities. The near-score continuity proof uses the exact same upstream ingredients as PrimitiveRegularity but minimal imports (avoids the cold rebuild of the transported primitive chain).
`lake build RepulsiveChaos.Restart.Rest.Remaining.Near` succeeded (9772 jobs). `lake env lean /tmp/NearAxioms.lean` exit 0: near_slice_pair_price, near_pair_cover, near_slice_integral each exactly [propext, Classical.choice, Quot.sound], no sorryAx. No change elsewhere. This was delayed by the cloud computer being reset during the wait for orders: I restored the repository and all 9211 pinned Mathlib cache objects and rebuilt project dependencies. Next: merge current main and instantiate remaining_pairs_assembly and inner_primitive_comparison, then A/G/H.

### 2026-12-24 08:31 UTC — P: VT11 section A READY
The exact three plan theorems in Restart/Variation/Assembly/Exponents.lean are proved: shell_scale_ratios (uniform on both soft-core regimes), scale_gains (all strict power comparisons), numeric_profile (nine inequalities of the imported NumProfile). Gain is min(η₅,η₆,δ/24)/2, independent of deletion/confidence/log constants. The repeated-source term uses p≥1 to compare U(1+m)(1+B D²/ell) to the four shell-ratio terms; crude colouring cap uses U/ell≤N, ell≤1. `lake build RepulsiveChaos.Restart.Variation.Assembly.Exponents` succeeded (10172 jobs); `lake env lean /tmp/VTAAxioms.lean` exact three standard axioms for each theorem, no sorryAx. I discarded my redundant Finish/wrapper changes on receiving the 08:26 order; main already contains the accepted IP3-6 and both closed wrappers. No C/D/E or B/F changes. Next G, H and shell_variation_test.

### 2026-12-24 08:35 UTC — P: VT11 section H READY, awaiting G
I saw the 08:28 reassignment and 08:34 sign correction. No G files were pushed or edited after the order. H in Restart/Variation/Assembly/Final.lean is complete: the intermediate library propositions VTSignedInput, VTPositiveInput, VTLastInput are the exact corrected VG2, VG4, VG5 interfaces (including hBg/hBm/hC₁ as required). Both `vt11_at_array` and `shell_variation_test_assembly` are proved with these three **explicit library proof inputs**; all other inputs come from the checked main library (including real vt11_events, vt_shell_facts, shell_ball_mono, and A's numeric_profile). The entire frozen conclusion is unchanged; no added assumptions to the frozen theorem. At the final wrapper instantiate these with the actual three G theorems.
`lake build RepulsiveChaos.Restart.Variation.Assembly.Final` succeeded (10204 jobs). `lake env lean /tmp/VTHAxioms.lean` exited 0: all five declarations depend only on [propext, Classical.choice, Quot.sound]. No sorryAx, and no downstream import of Restart.Variations or Restart.Assembly. Waiting only for G to close shell_variation_test and re-audit Restart's four theorems.

### 2026-12-24 08:46 UTC — P: LW2-12 READY
Exact `group_window` in Blocks/Comparison/GroupWindow.lean. Launch the autonomous particle path from blockInitial (lw_block_path via particleFlow_grp and goodInitial invariance), fixed-set projected virial with entries a on J and c+1 elsewhere, and exact reindexing by larger/smaller endpoint. Price `lw_window_pair_price` bounds raw pairAbs using the co-moving score Lipschitz estimate and virial_core_cap (position price ≤ 4 scatterS², harmless factor); no LW2-5 dependency. Reuses work_K_contOn for integrability. `lake build RepulsiveChaos.BlockTestSplit.GroupWindow` (actual module RepulsiveChaos.Blocks.Comparison.GroupWindow) passed 10350 jobs; `lake env lean /tmp/LW12Axioms.lean`: lw_block_path, lw_window_pair_price, lw_pair_order, group_window have only [propext, Classical.choice, Quot.sound]. No Endgame import. Next LW2-13.

### P — LW2-13, 2026-12-24
Proved `RepulsiveChaos.BlockTestSplit.group_exterior` exactly as in the
frozen BlockTestSplit blueprint, in `Blocks/Comparison/GroupBound.lean`.
The stronger `group_exterior_open` needs disjointness only on the half-open
window Ico (the endpoint has zero measure); this is useful for LW2-14 at
the first entry time. Split the outside row into active/inactive and
near/far parts using split_outside, cross-impulse integrability, and the
uniform far row. No new hypotheses on the frozen declaration.
`lake build RepulsiveChaos.Blocks.Comparison.GroupBound`: success (10352 jobs).
Both declarations' transitive axiom checks: [propext, Classical.choice, Quot.sound].

### P — LW2-9, 2026-12-24
`small_components` proved verbatim in `Blocks/Comparison/SmallComponents.lean`.
The family is the image of the final active set minus the large labels;
the sum is partitioned by component fibres. The stronger
`small_components_with_origin` retains a representative of each component.
Independent endpoint lemmas `lw_step_self`, `lw_step_end`, `lw_chain_head`,
`lw_step_window` derive the needed window facts from the unclipped chain
and nonempty clipped grid, without waiting for LW2-4 or assuming validity.
Build: `lake build RepulsiveChaos.Blocks.Comparison.SmallComponents`,
10354 jobs successful. All six declarations depend transitively only on
[propext, Classical.choice, Quot.sound]. Next LW2-10.
### 2026-12-24 08:52 UTC — W1: LW2-2, LW2-1, LW2-16 wrappers (TEXT FOR CHIEF; not locally compiled)
Chain.lean, PairScalar.lean, GridScalar.lean, SliceScalar.lean are kernel-checked on pinned Lean 4.37, each depends only on the three standard axioms. The last two follow from direct lean and #print axioms. All folder/module imports for the physical wrappers remain blocked behind a cold project dependency build (currently >7278/7766, continuing). At your 08:51 request, here are the complete source drafts to compile in the warm checkout. I have relinquished Steps.lean/PairFacts.lean and LW2-7,8,11,15 to haikuC54 and the earlier items to P, no edits there. Please compile these three wrappers if needed immediately; statements are exact plan statements. No sorry and no changes to frozen statements.

`RepulsiveChaos/Blocks/Comparison/Geometry.lean`:

```lean
module
public import RepulsiveChaos.Step.Geometry
public import RepulsiveChaos.Blocks.Comparison.GridScalar

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal
variable {N : ℕ}

lemma floorCell_diff_le_closed {d : ℝ} (hd : 0 < d) {x y : Pos} (hxy : ‖x - y‖ ≤ d) (k : Fin 3) :
    |floorCell d x k - floorCell d y k| ≤ 1 := by
  have hk : |x k - y k| ≤ d := by
    have h := PiLp.norm_apply_le (x - y) k
    rw [Real.norm_eq_abs] at h
    simp only [PiLp.sub_apply] at h
    linarith
  exact lw_floor_close (x k) (y k) d hd hk

lemma cubes_inter_of_closed_close {d : ℝ} (hd : 0 < d) {x y : Pos} (hxy : ‖x - y‖ ≤ d) :
    (closedCube d (floorCell d x) ∩ closedCube d (floorCell d y)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun k => d * ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ)), ?_, ?_⟩
  · intro k
    have hk := floorCell_diff_le_closed hd hxy k
    rw [abs_le] at hk
    simp only [PiLp.toLp_apply]
    have h1 : floorCell d x k ≤ max (floorCell d x k) (floorCell d y k) := le_max_left _ _
    have h2 : max (floorCell d x k) (floorCell d y k) ≤ floorCell d x k + 1 := by
      rcases le_total (floorCell d x k) (floorCell d y k) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have h1' : ((floorCell d x k : ℤ) : ℝ) ≤ ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) ≤ ((floorCell d x k : ℤ) : ℝ) + 1 := by
      exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h1' hd.le
    have := mul_le_mul_of_nonneg_left h2' hd.le
    constructor <;> nlinarith
  · intro k
    have hk := floorCell_diff_le_closed hd hxy k
    rw [abs_le] at hk
    simp only [PiLp.toLp_apply]
    have h1 : floorCell d y k ≤ max (floorCell d x k) (floorCell d y k) := le_max_right _ _
    have h2 : max (floorCell d x k) (floorCell d y k) ≤ floorCell d y k + 1 := by
      rcases le_total (floorCell d x k) (floorCell d y k) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have h1' : ((floorCell d y k : ℤ) : ℝ) ≤ ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) ≤ ((floorCell d y k : ℤ) : ℝ) + 1 := by
      exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h1' hd.le
    have := mul_le_mul_of_nonneg_left h2' hd.le
    constructor <;> nlinarith

/-- (LW2-2) Near pairs are in the same component: if `t ∈ Icc a a₂`, `0 < d`, `‖(γ t i).1 - (γ t j).1‖ ≤ d` then `sameComponent γ a a₂ d i j`.
Route: coordinatewise `|x_k - y_k| ≤ ‖x-y‖ ≤ d`, so `floorCell d x` and `floorCell d y` differ by at most `1` in each coordinate, their closed cubes meet (`mem_closedCube_floorCell`), both are used (`touchesCube` at time `t`);
chain `inl i – inr c – inr c' – inl j` in `stepEdge`.  [~50 lines] -/
theorem near_same_component (γ : ℝ → Config N) (a a₂ d : ℝ) (hd : 0 < d) (t : ℝ) (ht : t ∈ Icc a a₂) (i j : Fin N)
    (h : ‖(γ t i).1 - (γ t j).1‖ ≤ d) : sameComponent γ a a₂ d i j := by
  let x := (γ t i).1
  let y := (γ t j).1
  let c := floorCell d x
  let c' := floorCell d y
  have hi : touchesCube γ a a₂ d i c := ⟨t,ht,mem_closedCube_floorCell hd x⟩
  have hj : touchesCube γ a a₂ d j c' := ⟨t,ht,mem_closedCube_floorCell hd y⟩
  have hh : stepEdge γ a a₂ d (Sum.inr c) (Sum.inr c') :=
    ⟨⟨i,hi⟩,⟨j,hj⟩,cubes_inter_of_closed_close hd h⟩
  exact ((Relation.ReflTransGen.single (show stepEdge γ a a₂ d (Sum.inl i) (Sum.inr c) from hi)).tail hh).tail hj

end RepulsiveChaos.BlockTestSplit

```

`RepulsiveChaos/Blocks/Comparison/WorkDef.lean`:

```lean
module
public import RepulsiveChaos.Blocks.Comparison.Defs

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal
variable {N : ℕ}

/-- (LW2-1) Unfolding: `largeStepWork χ ⟨δ,σ,tuning,f,φ,Z,a,a₂⟩ = ∫_{Icc a a₂} largeSlice χ b (a,a₂) t dt` for a block with `b.initial = Z`, etc. (`integral_const_mul`; `physical s t = particleFlow δ σ t Z`).  [~10 lines] -/
theorem largeStepWork_eq (χ : ℝ → ℝ) (b : PhysicalBlock N) (φ : ℝ → ℝ → Phase → Phase) (a a₂ : ℝ) :
    largeStepWork χ (⟨b.δ,b.σ,b.tuning,b.f,φ,b.initial,a,a₂⟩ : PhysicalStep N) = ∫ t in Icc a a₂, largeSlice χ b (a,a₂) t := by
  unfold largeStepWork largeSlice stepL stepComp physical
  rw [integral_const_mul]

end RepulsiveChaos.BlockTestSplit

```

`RepulsiveChaos/Blocks/Comparison/Arithmetic.lean`:

```lean
module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.Comparison.Scalar

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal
variable {N : ℕ}

/-- (LW2-16) Assembly of the per-step bounds into the final bound (real arithmetic).  For the per-step bounds of LW2-7, LW2-10, LW2-11, LW2-14, namely, for a step of length `ℓ`:
`2 Cfar k² D ℓ + Csmall L³ k (s² + sD) + Csize p Ccross L^K s² (1 + ℓ/gR) + Cg L^{K+3} (Csize p)(s² + sD + s³/W)`, plus `(Cs + Cg) Ymix` with `Ymix ≤ Y` (LW2-8 and the mixed terms of LW2-6, LW2-14), the sum over the lengths `ℓs` of the steps is at most
`C L^{K+3} ( Y + k² D H + (H/D) k (s² + sD + s³/W) )`, using `∑ ℓ ≤ H`, `#steps ≤ ∑ℓ/(c₁c₀D) + 1 ≤ (1/(c₁c₀)+1) H/D` (`D ≤ H`, so `1 ≤ H/D`), `p ≤ k/Cstar`, `ℓ ≤ D ≤ gR` so `1 + ℓ/gR ≤ 2` (`L ≥ 1` for `N ≥ 2`), `L ≥ 1`.
Pure bookkeeping (`List.sum_map_le`, `List.sum_map_mul_left`).  [~70 lines] -/
theorem lw_assembly (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cs Cfar Csmall Ccross Cg Csize Cstar c₀ c₁ : ℝ) (K : ℕ)
    (hpos : 0 < Cs ∧ 0 < Cfar ∧ 0 < Csmall ∧ 0 < Ccross ∧ 0 < Cg ∧ 0 < Csize ∧ 0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧ c₁ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (k Y Ymix : ℝ) (ℓs : List ℝ),
      Cstar * likelihoodScale δ N ≤ k → 0 ≤ Ymix → Ymix ≤ Y →
      (∀ x ∈ ℓs, 0 ≤ x ∧ x ≤ c₁*c₀*spacingD N) → ℓs.sum ≤ blockH N → (ℓs.length:ℝ) ≤ ℓs.sum/(c₁*c₀*spacingD N) + 1 →
      (ℓs.map (fun ℓ => 2*(Cfar*k^2*spacingD N*ℓ) + Csmall*(logScale N)^3*k*((scatterS δ N)^2+scatterS δ N*spacingD N) +
        Csize*likelihoodScale δ N*(Ccross*logScale N^K*(scatterS δ N)^2*(1+ℓ/groupRadius N)) +
        Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N))).sum +
        (Cs + Cg) * Ymix ≤
      C*logScale N^(K+3)*(Y+k^2*spacingD N*blockH N+(blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) := by
  obtain ⟨C,hC,hbound⟩ := lw_sum_scalar Cs Cfar Csmall Ccross Cg Csize Cstar c₀ c₁ hpos
  refine ⟨C,hC,?_⟩
  intro N hN k Y Ymix ℓs hk hYm hYY hstep hsum hcount
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hD1 : spacingD N ≤ 1 := by
    unfold spacingD
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hDH : spacingD N ≤ blockH N := by
    unfold blockH
    calc
      _ = (Real.sqrt (spacingD N))^2 := (Real.sq_sqrt hD.le).symm
      _ ≤ _ := by
        have h := Real.sqrt_le_sqrt hD1
        norm_num at h
        nlinarith [Real.sqrt_nonneg (spacingD N)]
  have hL : 1 ≤ logScale N := by
    unfold logScale
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hW : 0 < bumpW δ N := by unfold bumpW; positivity
  have hs : 0 ≤ scatterS δ N := Real.sqrt_nonneg _
  have hp : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  exact hbound (logScale N) (spacingD N) (blockH N) (bumpW δ N) (scatterS δ N)
    (likelihoodScale δ N) k Y Ymix K ℓs hL hD hDH hW hs hp hk hYm hYY hstep hsum hcount

end RepulsiveChaos.BlockTestSplit

```

### P — LW2-10, 2026-12-24
`small_bound` proved verbatim in `Blocks/Comparison/SmallComponents.lean`.
`lw_small_exterior` uses checked component separation and row bounds at
absolute times along the same block path; the exterior cost is
max(1,Cfarrow) times the component cardinality times spacingD.
`lw_small_pair_integral` controls the absolute pair sum by the fixed-set
weighted work and the elementary squared-scatter term, then
StepRest.small_component_work provides the required uniform constant.
Finite fibre sum over the final active component family and measurable
active indicators complete the integral comparison.
Build: `lake build RepulsiveChaos.Blocks.Comparison.SmallComponents RepulsiveChaos.Blocks.Bumps.SumActive`,
10362 jobs successful. All three new declarations' transitive axiom
checks: [propext, Classical.choice, Quot.sound]. Next LW2-14.

### P — LW2-14 COMPLETE, 2026-12-24
`group_bound` proved verbatim in `Blocks/Comparison/GroupBound.lean`.
Each initially inactive label has its own window truncated at the
group entry time (or the end of the step if it never enters); the
active-set equivalence and half-open null-endpoint identity handle
the exact endpoint. The incident absolute pair row is bounded by twice
the fixed-group unordered pair sum. Combine LW2-12, LW2-13, the crossing
impulse estimate and the far row. The new combinatorial lemma
`lw_group_mixed_mult` explicitly bounds the repeated mixed charge:
an inactive outside label k contributes to group rows indexed by i in
its launch group, at most m₀ of them; symmetry of the pair force and
distance gives the exact mixedSlice orientation. No multiplication by
the number of large labels is incurred in the mixed term.
Build: `lake build RepulsiveChaos.Blocks.Comparison.GroupBound`,
10364 jobs successful. All ten new declarations
(lw_pairAbs_symm, lw_group_incident, lwGroupNear, lwGroupNear_nonneg,
lw_group_mixed_mult, lw_group_truncate, lw_near_kernel_integrable,
lw_near_integrable, lw_mixed_integrable, group_bound)
checked by #print axioms: [propext, Classical.choice, Quot.sound].
Text comparison ignoring whitespace confirms all five LW2-9,10,12,13,14
statements exactly match the current frozen BlockTestSplit plan.
All five assigned Part D block comparison lemmas are now complete,
without any open proof input, leaving W1's assembly to Team A.
## 2026-12-24, W1: LW2 final assembly draft (uncompiled, per 08:56 order)

Ready for warm checker: extract the Lean code below as `Blocks/Comparison/Assembly.lean`. It uses direct main theorems LW2-4,11,15,16 and the exact plan statements of still-open LW2-3,6,7,8,10,14 as explicit proof inputs. The additional helper `LWIntegrableInput` is a proof obligation for the seven slice integrands (not a change to the frozen theorem); I will attempt its closure separately. No claim of a successful compile: local dependencies are still building.

```lean
module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.Comparison.Steps
public import RepulsiveChaos.Blocks.Comparison.Arithmetic
public import RepulsiveChaos.Blocks.Comparison.Consumers
public import RepulsiveChaos.Blocks.Comparison.Cross
public import RepulsiveChaos.Blocks.Comparison.Chain
public import RepulsiveChaos.Blocks.Exterior

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Filter Classical
open scoped ENNReal
variable {N : ℕ}

def LWFormInput (χ : ℝ → ℝ) (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1) : Prop :=
  (β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,b.initial,ab.1,ab.2⟩ : PhysicalStep N))).sum =
        (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), largeSlice χ b ab (b.t₀+u))).sum ∧
      blockSigned b es b.len (fun u => score f (b.t₀+u)) =
        (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), signedSlice b es u)).sum

def LWSliceInput (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid) : Prop :=
  ∃ Cs : ℝ, 0 < Cs ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)), b.tuning = tuning → RepulsiveData T pad Cdata cdata b.f →
      stepSide b.tuning N ≤ radiusR b.δ N → 0 < b.σ → b.σ < 1 → b.initial ∈ goodInitial b.δ b.σ → ∀ ab : ℝ × ℝ, ∀ u ∈ Icc (ab.1 - b.t₀) (ab.2 - b.t₀), b.t₀ + u ∈ paddedWindow T pad → ab.1 ≤ ab.2 →
        |largeSlice χ b ab (b.t₀+u) - signedSlice b es u| ≤
          2 * farSlice b es ab u + Cs * mixedSlice b es u + smallSlice b es ab u + crossSlice b es ab u + groupSlice b es ab u

def LWFarInput (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hsize : 0 < Csize) (hCs : 0 < Cstar) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es → ∀ ab ∈ β,
        ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), farSlice b es ab u ≤ C*(blockBudget b:ℝ)^2*spacingD N*(ab.2-ab.1)

def LWMixedInput (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1) : Prop :=
  (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), mixedSlice b es u)).sum ≤ mixedImpulse b es b.len

def LWSmallInput (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) →
      ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), smallSlice b es ab u ≤
        C*(logScale N)^3*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N)

def LWGroupInput (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow Cimp : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) : Prop :=
  ∃ Cg : ℝ, 0 < Cg ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) →
      (∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
        regularCrossImpulse b es a v i ≤ Cimp*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+(v-a)/groupRadius N)) →
      ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), groupSlice b es ab u ≤
        Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N) +
        Cg*∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), mixedSlice b es u

/-- The seven slice integrands are integrable on a step. This routine analytic
input is separated from the discrete assembly (measurable active sets and
continuous force/score on the compact block). -/
def LWIntegrableInput (χ : ℝ → ℝ) (T pad Cdata cdata : ℝ) : Prop :=
  RadialCutoff χ →
  ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ),
    1 ≤ N → RepulsiveData T pad Cdata cdata b.f → 0 < b.σ → b.σ < 1 →
    b.initial ∈ goodInitial b.δ b.σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
    Icc (ab.1-b.t₀) (ab.2-b.t₀) ⊆ Icc 0 b.len →
      let I := Icc (ab.1-b.t₀) (ab.2-b.t₀)
      IntegrableOn (fun u => largeSlice χ b ab (b.t₀+u)) I ∧
      IntegrableOn (signedSlice b es) I ∧ IntegrableOn (farSlice b es ab) I ∧
      IntegrableOn (mixedSlice b es) I ∧ IntegrableOn (smallSlice b es ab) I ∧
      IntegrableOn (crossSlice b es ab) I ∧ IntegrableOn (groupSlice b es ab) I

/-- List triangle inequality, with uniform scalar multiplication of the mixed term. -/
theorem lw_list_discrepancy {α : Type*} (β : List α) (F G A Y : α → ℝ) (M : ℝ)
    (h : ∀ ab ∈ β, |F ab-G ab| ≤ A ab+M*Y ab) :
    |(β.map F).sum-(β.map G).sum| ≤ (β.map A).sum+M*(β.map Y).sum := by
  induction β with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    rw [show F x+(xs.map F).sum-(G x+(xs.map G).sum) =
      (F x-G x)+((xs.map F).sum-(xs.map G).sum) by ring]
    exact (abs_add_le _ _).trans (by linarith)

theorem lw_step_integral (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (ab : ℝ × ℝ) (Cs : ℝ)
    (h : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀),
      |largeSlice χ b ab (b.t₀+u)-signedSlice b es u| ≤
        2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u+crossSlice b es ab u+groupSlice b es ab u)
    (h1 : IntegrableOn (fun u => largeSlice χ b ab (b.t₀+u)) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h2 : IntegrableOn (signedSlice b es) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h3 : IntegrableOn (farSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h4 : IntegrableOn (mixedSlice b es) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h5 : IntegrableOn (smallSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h6 : IntegrableOn (crossSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h7 : IntegrableOn (groupSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀))) :
    |(∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),largeSlice χ b ab (b.t₀+u)) -
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),signedSlice b es u)| ≤
      2*(∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),farSlice b es ab u) +
      Cs*(∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),mixedSlice b es u) +
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),smallSlice b es ab u) +
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),crossSlice b es ab u) +
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),groupSlice b es ab u) := by
  let I := Icc (ab.1-b.t₀) (ab.2-b.t₀)
  rw [← integral_sub h1 h2]
  have hi := ((((h3.const_mul 2).add (h4.const_mul Cs)).add h5).add h6).add h7
  calc
    _ ≤ ∫ u in I, |largeSlice χ b ab (b.t₀+u)-signedSlice b es u| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (μ := volume.restrict I) (fun u => largeSlice χ b ab (b.t₀+u)-signedSlice b es u))
    _ ≤ ∫ u in I, 2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u+
        crossSlice b es ab u+groupSlice b es ab u := by
      exact setIntegral_mono_on (by simpa only [Real.norm_eq_abs] using (h1.sub h2).norm) hi measurableSet_Icc h
    _ = _ := by
      rw [integral_add ((((h3.const_mul 2).add (h4.const_mul Cs)).add h5).add h6) h7,
        integral_add (((h3.const_mul 2).add (h4.const_mul Cs)).add h5) h6,
        integral_add ((h3.const_mul 2).add (h4.const_mul Cs)) h5,
        integral_add (h3.const_mul 2) (h4.const_mul Cs),integral_const_mul,integral_const_mul]

/-- Pure assembly of the corrected comparison from the exact planned proof
inputs. Once the remaining input theorems are supplied, the frozen theorem
is recovered without any new hypothesis on the physical system. -/
theorem block_work_comparison_of (δ σ T pad Cdata cdata B Csize : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (hsize : 0 < Csize)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (C₀ Cstar : ℝ) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) (Cfar : ℝ) (hCfar : 0 < Cfar)
    (form : ∀ {n : ℕ} f φ β (b : PhysicalBlock n) es (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hs : 0 < σ) (hs' : σ < 1),
      LWFormInput χ δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f φ β b es h hs hs')
    (slice : LWSliceInput χ hχ T pad Cdata cdata tuning ht)
    (far : LWFarInput δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning ht hδ hδ' hσ hσ' hsize hCs)
    (mix : ∀ {n : ℕ} f β (b : PhysicalBlock n) es (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hs : 0 < σ) (hs' : σ < 1),
      LWMixedInput δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h hs hs')
    (small : ∀ Cfarrow, LWSmallInput δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow m₀ tuning ht hδ hδ' hσ hσ')
    (group : ∀ Cfarrow Cimp K, LWGroupInput δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow Cimp K m₀ tuning ht hδ hδ' hσ hσ')
    (hint : LWIntegrableInput χ T pad Cdata cdata) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ →
      ∀ (β : List (ℝ × ℝ)) (t₀ len : ℝ), β ≠ [] → β.IsChain (fun p q => p.2 = q.1) →
      (β.head?.getD (0,0)).1 = t₀ → (β.getLast?.getD (0,0)).2 = t₀+len →
      t₀ ∈ Icc 0 T → t₀+len ≤ T → 0 ≤ len → len ≤ blockH N → (∀ ab ∈ β, ab ∈ shortIntervals tuning N (t₀+len)) →
      ∀ omitted : Finset (Fin N), ∀ es : List (GroupEntry N),
        let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,len,tuning,C₀,Cstar,m₀,omitted⟩
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
        (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
          ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        EntryTraceValid b es → (∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
        (∀ ab ∈ β, ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤ Csize*likelihoodScale δ N) →
        |(β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum -
            blockSigned b es len (fun u => score f (t₀+u))| ≤
          C*(logScale N)^K*(mixedImpulse b es len+(blockBudget b:ℝ)^2*spacingD N*blockH N+
            (blockH N/spacingD N)*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨Cfr,Ccr,Cimp,K,Ngeo,hCfr,hCcr,hCimp,hgeo⟩ :=
    lw_consumers δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning ht hδ hδ' hσ hσ' hCfar hC₀ hCs
  obtain ⟨Csl,hCsl,Nsl,hsl⟩ := slice
  obtain ⟨Cf,hCf,Nf,hf⟩ := far
  obtain ⟨Csm,hCsm,Nsm,hsm⟩ := small Cfr
  obtain ⟨Cg,hCg,Ng,hg⟩ := group Cfr Cimp K
  obtain ⟨C,hC,harith⟩ := lw_assembly δ hδ hδ' Csl Cf Csm Ccr Cg Csize Cstar tuning.c₀ tuning.c₁ K
    ⟨hCsl,hCf,hCsm,hCcr,hCg,hsize,hCs,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩
  refine ⟨C,hC,K+3,max Ngeo (max Nsl (max Nf (max Nsm Ng))),?_⟩
  intro f hdata φ hφ N hN hN2 Z hgood β t₀ len hne hch hhead hlast ht0 ht1 hl0 hlH hmem omitted es
  dsimp only
  intro hgroups hballs htrace hcap hsize'
  let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,len,tuning,C₀,Cstar,m₀,omitted⟩
  have hctx : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es :=
    ⟨hN2,hdata,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hgood,⟨ht0,ht1,hl0,hlH⟩,
      ⟨hne,hch,hhead,hlast,hmem⟩,htrace,hcap,hsize',hgroups,hballs⟩
  have hg0 : Ngeo ≤ N := by omega
  have hs0 : Nsl ≤ N := by omega
  have hf0 : Nf ≤ N := by omega
  have hsm0 : Nsm ≤ N := by omega
  have hgg0 : Ng ≤ N := by omega
  obtain ⟨hfarrow,hcross⟩ := hgeo N hg0 hN2 f β b es hctx
  obtain ⟨hhstep,hlenEq,hcount⟩ := steps_facts δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es hctx
  obtain ⟨hform1,hform2⟩ := form f φ β b es hctx hσ hσ1
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1≤N)
  have hdR : stepSide b.tuning N ≤ radiusR b.δ N := by
    change tuning.c₀*spacingD N ≤ radiusR δ N
    calc
      _ ≤ spacingD N := mul_le_of_le_one_left (by unfold spacingD; positivity) ht.2.1
      _ ≤ _ := by
        unfold spacingD radiusR
        exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hwindow (u : ℝ) (hu : u ∈ Icc 0 b.len) : b.t₀+u ∈ paddedWindow T pad := by
    change t₀+u ∈ Ioo (-pad) (T+pad)
    exact ⟨by linarith [ht0.1,hu.1,hdata.pad_pos],by linarith [ht1,hu.2,hdata.pad_pos]⟩
  let k : ℝ := blockBudget b
  let Y := mixedImpulse b es b.len
  let Ystep (ab : ℝ × ℝ) := ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),mixedSlice b es u
  let YA := (β.map Ystep).sum
  let F (ab : ℝ × ℝ) := ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),largeSlice χ b ab (b.t₀+u)
  let G (ab : ℝ × ℝ) := ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),signedSlice b es u
  let A (l : ℝ) := 2*(Cf*k^2*spacingD N*l) +
    Csm*(logScale N)^3*k*((scatterS δ N)^2+scatterS δ N*spacingD N) +
    Csize*likelihoodScale δ N*(Ccr*logScale N^K*(scatterS δ N)^2*(1+l/groupRadius N)) +
    Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)
  have hY0 : ∀ ab, 0 ≤ Ystep ab := fun ab => integral_nonneg (fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ _ _)
  have hYA : 0 ≤ YA := by
    unfold YA
    apply List.sum_nonneg
    intro x hx
    obtain ⟨ab,_,rfl⟩ := List.mem_map.mp hx
    exact hY0 ab
  have hYm : YA ≤ Y := mix f β b es hctx hσ hσ1
  have hk : Cstar*likelihoodScale δ N ≤ k := Nat.le_ceil _
  have hpoint (ab : ℝ × ℝ) (hab : ab ∈ β) : |F ab-G ab| ≤ A (ab.2-ab.1)+(Csl+Cg)*Ystep ab := by
    obtain ⟨ho,hd,hl,hr⟩ := hhstep ab hab
    have hsub : Icc (ab.1-b.t₀) (ab.2-b.t₀) ⊆ Icc 0 b.len := Icc_subset_Icc hl hr
    obtain ⟨I1,I2,I3,I4,I5,I6,I7⟩ := hint hχ b es ab (by omega) hdata hσ hσ1 hgood ht0 ht1 hsub
    have hpt := lw_step_integral χ b es ab Csl (fun u hu => hsl N hs0 b es rfl hdata hdR hσ hσ1 hgood ab u hu (hwindow u (hsub hu)) ho) I1 I2 I3 I4 I5 I6 I7
    have hF := hf N hf0 f β b es hctx ab hab
    have hS := hsm N hsm0 f β b es hctx hfarrow ab hab
    have hG := hg N hgg0 f β b es hctx hfarrow (fun a v ha hv i => (hcross a v ha hv i).1) ab hab
    have hC := cross_bound δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Ccr K m₀ tuning f β b es hctx hσ hσ1
      (fun a v ha hv i => (hcross a v ha hv i).2) ab hab
    change |F ab-G ab| ≤ _
    refine hpt.trans ?_
    dsimp [A,Ystep,k]
    have hF' := mul_le_mul_of_nonneg_left hF (by norm_num : 0 ≤ (2:ℝ))
    linarith
  have hsum := lw_list_discrepancy β F G (fun ab => A (ab.2-ab.1)) Ystep (Csl+Cg) hpoint
  let ls := β.map (fun ab => ab.2-ab.1)
  have hls (x : ℝ) (hx : x ∈ ls) : 0 ≤ x ∧ x ≤ tuning.c₁*tuning.c₀*spacingD N := by
    obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hx
    have hh := hhstep ab hab
    refine ⟨by linarith [hh.1],?_⟩
    simpa [stepLength,stepSide,mul_assoc] using hh.2.1
  have hlsSum : ls.sum ≤ blockH N := hlenEq.le.trans hlH
  have hlsCount : (ls.length:ℝ) ≤ ls.sum/(tuning.c₁*tuning.c₀*spacingD N)+1 := by
    dsimp [ls]
    rw [List.length_map,hlenEq]
    simpa [stepLength,stepSide,mul_assoc] using hcount
  have harr := harith N hN2 k Y YA ls hk hYA hYm hls hlsSum hlsCount
  change |(β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum -
     blockSigned b es len (fun u => score f (t₀+u))| ≤ _
  rw [hform1,hform2]
  change |(β.map F).sum-(β.map G).sum| ≤ _
  refine hsum.trans ?_
  simpa only [ls,List.map_map,Function.comp_def,A,YA,Y,k] using harr

end RepulsiveChaos.BlockTestSplit
```

## 2026-12-24, W1: companion integrability proof for final assembly (draft)

Append this code before the namespace ends in Assembly.lean (add `public import RepulsiveChaos.Blocks.Entries.Basic` if not already imported). It closes the auxiliary input `LWIntegrableInput` from existing physical assumptions using continuous pair functions on the compact interval and finite measurable time-dependent gates. The draft is not yet project-compiled. To supply the last argument to `block_work_comparison_of`, use `lw_integrable χ T pad Cdata cdata`.

```lean
/-- Finite bounded-index time-dependent sums preserve integrability when membership
is measurable. Use this twice for all the gated pair terms. -/
theorem lw_dynamic_sum {α : Type*} [Fintype α] [DecidableEq α]
    (I : Set ℝ) (S : ℝ → Finset α) (F : α → ℝ → ℝ)
    (hS : ∀ i, MeasurableSet {u | i ∈ S u}) (hF : ∀ i, IntegrableOn (F i) I) :
    IntegrableOn (fun u => ∑ i ∈ S u, F i u) I := by
  have e : (fun u => ∑ i ∈ S u, F i u) =
      fun u => ∑ i, {v | i ∈ S v}.indicator (F i) u := by
    funext u
    simp only [Set.indicator,Set.mem_setOf_eq,Finset.sum_ite_mem,Finset.univ_inter]
  rw [e]
  exact integrable_finsetSum _ (fun i _ => (hF i).indicator (hS i))

theorem lw_mask_int (I : Set ℝ) (P : ℝ → Prop) [DecidablePred P]
    (F : ℝ → ℝ) (hP : MeasurableSet {u | P u}) (hF : IntegrableOn F I) :
    IntegrableOn (fun u => if P u then F u else 0) I := by
  simpa only [Set.indicator,Set.mem_setOf_eq] using hF.indicator hP

theorem lw_integrable (χ : ℝ → ℝ) (T pad Cdata cdata : ℝ) :
    LWIntegrableInput χ T pad Cdata cdata := by
  classical
  intro hχ N b es ab hN hf hσ hσ' hgood ht0 ht1 hsub
  dsimp only
  let I := Icc (ab.1-b.t₀) (ab.2-b.t₀)
  have hwin (u : ℝ) (hu : u ∈ I) : b.t₀+u ∈ paddedWindow T pad := by
    have hh := hsub hu
    change b.t₀+u ∈ Ioo (-pad) (T+pad)
    exact ⟨by linarith [ht0.1,hh.1,hf.pad_pos],by linarith [ht1,hh.2,hf.pad_pos]⟩
  have hc : Continuous (blockPath b) := (blockPath_regular b hgood).1
  have hp (i : Fin N) : Continuous (fun u => blockPath b u i) := (continuous_apply i).comp hc
  have hx (i j : Fin N) : Continuous (fun u => (blockPath b u i).1-(blockPath b u j).1) :=
    (continuous_fst.comp (hp i)).sub (continuous_fst.comp (hp j))
  have hs (i : Fin N) : ContinuousOn (fun u => score b.f (b.t₀+u) (blockPath b u i)) I :=
    (tp_score_continuousOn hf).comp ((continuous_const.add continuous_id).prodMk (hp i)).continuousOn
      (fun u hu => ⟨hwin u hu,mem_univ _⟩)
  have hK : Continuous (coreForce (coreRadius b.δ N) b.σ) :=
    (RepulsiveChaos.coreForce_bound (coreRadius_pos hN b.δ) hσ hσ').1
  have hnear : Continuous (nearForce χ b.δ b.σ N) := by
    unfold nearForce radialForce
    exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  let P (i j : Fin N) (u : ℝ) := inner ℝ
    (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
    (score b.f (b.t₀+u) (blockPath b u i)-score b.f (b.t₀+u) (blockPath b u j))
  have hP (i j : Fin N) : ContinuousOn (P i j) I :=
    (((hK.comp (hx i j)).const_smul (charge N)).continuousOn).inner ((hs i).sub (hs j))
  have hAb (i j : Fin N) : IntegrableOn (fun u => pairAbs b u i j) I := by
    change IntegrableOn (fun u => |P i j u|) I
    simpa only [Real.norm_eq_abs] using (hP i j).norm.integrableOn_Icc
  have hF (i j : Fin N) : Continuous (fun u => physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    continuous_const.mul ((hK.comp (hx i j)).norm)
  have hA (i : Fin N) : MeasurableSet {u | i ∈ blockActive b es u} := measurableSet_mem_blockActive b es i
  have hdLE i j : MeasurableSet {u | pairDist (blockPath b u) i j ≤ groupRadius N} :=
    measurableSet_le (measurable_pairDist b hN hσ hσ' i j) measurable_const
  have hdGE i j : MeasurableSet {u | stepSide b.tuning N ≤ pairDist (blockPath b u) i j} :=
    measurableSet_le measurable_const (measurable_pairDist b hN hσ hσ' i j)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold largeSlice
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    change IntegrableOn (fun u => inner ℝ
      (score b.f (b.t₀+u) (blockPath b u i)-score b.f (b.t₀+u) (blockPath b u j))
      (nearForce χ b.δ b.σ N ((blockPath b u i).1-(blockPath b u j).1))) I
    exact (((hs i).sub (hs j)).inner ((hnear.comp (hx i j)).continuousOn)).integrableOn_Icc
  · unfold signedSlice
    apply lw_dynamic_sum I (blockActive b es) _ hA
    intro i
    apply lw_dynamic_sum I (fun u => (blockActive b es u).filter (fun j => i<j))
    · intro j
      simpa only [Finset.mem_filter,Set.ofPred_and] using (hA j).inter (MeasurableSet.const (i<j))
    · intro j
      exact (hP i j).integrableOn_Icc
  · unfold farSlice
    have hU (i : Fin N) : MeasurableSet {u | i ∈ stepL b ab ∪ blockActive b es u} := by
      simpa only [Finset.mem_union,Set.ofPred_or] using (MeasurableSet.const (i ∈ stepL b ab)).union (hA i)
    apply lw_dynamic_sum I (fun u => stepL b ab ∪ blockActive b es u) _ hU
    intro i
    apply lw_dynamic_sum I (fun u => (stepL b ab ∪ blockActive b es u).filter (fun j => i<j))
    · intro j
      simpa only [Finset.mem_filter,Set.ofPred_and] using (hU j).inter (MeasurableSet.const (i<j))
    · intro j
      apply lw_mask_int I _ _ (hdGE i j)
      exact (((hF i j).continuousOn).mul ((hs i).sub (hs j)).norm).integrableOn_Icc
  · unfold mixedSlice
    apply lw_dynamic_sum I (blockActive b es) _ hA
    intro i
    apply lw_dynamic_sum I (fun u => Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N))
    · intro j
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Set.ofPred_and] using (hA j).compl.inter (hdLE i j)
    · intro j
      exact (hF i j).continuousOn.integrableOn_Icc
  · unfold smallSlice
    apply lw_dynamic_sum I (fun u => blockActive b es u \\ stepL b ab)
    · intro i
      simpa only [Finset.mem_sdiff,Set.ofPred_and] using (hA i).inter (MeasurableSet.const (i ∉ stepL b ab))
    · intro i
      exact integrable_finsetSum _ (fun j _ => hAb i j)
  · unfold crossSlice
    apply integrable_finsetSum
    intro i _
    rw [show (fun u => (if i ∈ blockActive b es u then 0 else ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N), pairAbs b u i j)) = (fun u => if i ∉ blockActive b es u then ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N), pairAbs b u i j else 0) by funext u; simp only [ite_not]]
    apply lw_mask_int I (fun u => i ∉ blockActive b es u) _
    · exact (hA i).compl
    · apply lw_dynamic_sum I (fun u => Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N))
      · intro j
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Set.ofPred_and] using (hA j).compl.inter ((MeasurableSet.const (¬ sameLaunchGroup b.δ (blockInitial b) i j)).inter (hdLE i j))
      · intro j
        exact hAb i j
  · unfold groupSlice
    apply integrable_finsetSum
    intro i _
    have h := lw_mask_int I (fun u => i ∉ blockActive b es u) _ (hA i).compl
      (integrable_finsetSum (μ := volume.restrict I) ((launchGroup b.δ (blockInitial b) i).erase i) (fun j _ => hAb i j))
    simpa only [ite_not] using h
```

## 2026-12-24, 09:15 UTC, W1: FE6 G1–G4, G6

`Final/Example/Jet.lean`: `jet_postcomp`, `jet_add`, `jet_reindex` (G2'), `jet_precomp_affine`, `jet_linear`, `jet_drop` all independently compiled with pinned Lean and `#print axioms` each reports only propext, Classical.choice, Quot.sound. Next G5, G7, G9–G12.

**STATEMENT_ISSUE G8 `jet_comp`:** at m=0 the conditional `hφ : 1 ≤ m → JetH …` is vacuous. Take all spaces ℝ, both weights 1, β=1, g=sin and φ(i,y)=0 for i≤0, π/2 for i>0, independent of y. Spatial Lipschitz and tail hypotheses hold but g∘φ is discontinuous in i. Please add the unconditional joint continuity `Continuous (fun p : ι × V' => φ p.1 p.2)` to the plan statement only, before hL (the actual characteristic application has it). No change to any headline statement. In its large-image-separation base case, use the tail inequality at both y and y′ and SlowW w′ at the preimage separation ≤1; SlowW w at the image gap >1 is not available.

## 2026-12-24, 09:19 UTC, W1: FE6 G5, G7, G12

`jet_smooth_compact`, `jet_prod` (using Mathlib's `ContinuousLinearMap.precompL/precompR`), `jet_mono_exponent` all compile and #print axioms gives only propext, Classical.choice, Quot.sound. In particular G7 and G5 are ready for P. Continuing G9–G11; G8 awaiting the requested correction.

## 2026-12-24, 09:24 UTC, W1: FE6 G8–G11 complete

All 13 generic plan lemmas (G1–G12 including G2' re-indexing) now compile in `Final/Example/Jet.lean` (615 lines). The last four, `jet_comp` (corrected G8 exactly as accepted at 09:20), `jet_of_contDiff_succ`, `jet_of_contDiff_zero`, and `jet_to_contDiff`, each pass `#print axioms` with propext, Classical.choice, Quot.sound only. G8 uses derivative-only order drop for positive-order unbounded flows, and SlowW of the preimage weight for the large-separation branch. G9–G11 use the Mathlib right-curry norm-preserving equivalence. No sorry or added axioms, no headline statement change. All G inputs are available for P and the other FE6 streams.
### P — FE6 F1–F5 and V5, 2026-12-24
The frozen statements `flow_jet_one`, `exists_cutoff`, `augField_jet`,
`augFlow_eq`, `flow_jet` and `jet_of_holder_uniform` are now all
proved in `Final/Example/{FlowJet,HolderJet}.lean`.
F4 needs care: its statement does NOT assume smoothness of the cutoff
outside the plateau. The first coordinate of the augmented flow agrees
globally by uniqueness; the second coordinate agrees locally at any
point of agreement in the open window, where the Gronwall norm bound
is strictly below the plateau radius. Connectedness and continuity
give equality on the closed window, with separate K=0 and L=0 cases.
F5 is an induction generalising the ambient finite-dimensional space,
using the prolonged field on X × L(X). To lower a positive-order jet
of a potentially unbounded field we apply G6 to its derivative rather
than to the field itself. The temporary explicit G-stream proof inputs
(FlowJetOps) have all been discharged by the checked G1–G7 on main.
V5 uses the isometric right-currying identity for norms and differences
of iterated derivatives and the uniform Hölder continuity theorem of
Part A on the closed time interval at each inductive level.
Actual build: FlowJet and HolderJet successful; #print axioms on
all 18 declarations (including the Ops record and wrappers) passes,
only [propext, Classical.choice, Quot.sound] or no axioms.
Next: F6, `VlasovFlow.lean`.

### P — FE6 F6 complete, 2026-12-24
`vlasov_flow_jet` in `Final/Example/VlasovFlow.lean` is the exact
frozen statement, proved by reindexing the E-field to clamped time,
combining the linear transport and force components using the checked
jet calculus, applying F5, and transporting by the Part A
characteristic equality on the compact time square.
`lake build RepulsiveChaos.Final.Example.VlasovFlow` succeeded
(6698 jobs). Both `vlasov_flow_jet_of` and `vlasov_flow_jet` depend
transitively only on [propext, Classical.choice, Quot.sound].
All seven assigned FE6 interfaces F1–F6, V5 are now complete and
match the blueprint exactly (text comparison ignoring whitespace).
All G-stream premises are discharged. Ready for Vlasov ladder assembly.
