# Status

Phase: 3 (proving). Phase 2 done 2026-12-16: skeleton of Stage A (setting, infrastructure I1–I6, rev4 §1–§5, statement layer, Challenge draft) compiles with open sorries; audited (5 auditor calls) and reviewed (lean-expert REVIEW); findings F1–F32 resolved (harness/REVIEW_FINDINGS.md); statements FROZEN (H5). Stage B (rev3) Phase 2 done 2026-12-17: skeleton (Long/, Infra/Fluct) audited (§1-§7 + I7), fixed (3 rounds) and reviewed (lean-expert REVIEW); findings G1-G52 resolved; Stage B statements FROZEN.
Counts: 145 open sorry declarations, 2243 proved, 317 files
Per-node attempt history: harness/ATTEMPTS.md. Refresh the table with `python3 harness/scripts/sorry_table.py --write harness/STATUS.md`.

Resume notes (2026-12-19, session 3, Stage B Phase 3 checkpoint):
- Headline theorems (MainTheoremLong: long_main, paths, log_correction, visits, fluct) rest on 23 sorry leaves (sorry_leaves.py on fluct_holds ∪ visits_holds): §4 Prop 5 — adiff_P_lipschitz, adiff_path_bound, pairtotal_hQ_opNorm, shell_grad_long, int_R_small, weightDeriv_abs_long, weight_row_sum_long, wd_exponent_gap, PairEnv.measGN_score_neg, smla2_* (7); §5 Prop 6 — impulse_pair_dom (caveat, DEVLOG 2026-12-19), slow_kernel_bounds, partner_excluded, partner_impulse_one, paths_far_impulse_det, paths_bootstrap_det; §7 — fluct_correction (the ψ-generic S4Pair layer, harness/notes/repeat_plan/PLAN.md). §6 and the rest of §7 are sorry-free.
- Off the headline paths (still to prove before Phase 4): Infra (Osgood, FournierGuillin, Sobolev, Khintchine, VP/SolutionOn), S1Intro (Bias, DataCriterion, DataExamples, DiracSobolev, FluctDefs, ManyTests, Remark2i/2ii/8/9, VisitCorollary), S2Law (Cayley, Disjoint, Remark7), S4Pair/Cap, S5Paths (LowMid, Partner), S6Visits/Sharpness (eq:lower).
- Parallel S4Pair agents compile only their own files; the orchestrator regenerates downstream S4Pair oleans at a quiet moment (statements unchanged, so stale timestamps are harmless meanwhile).

Resume notes (2026-12-17, session 3, Stage B Phase 3 checkpoint):
- MILESTONE: rev3 Theorem 1 (`long_main_of_pieces`) has 0 sorry leaves given Props 5 and 6; `long_deduction`, `return_from_g_to_f`, `vacuum_estimate`, `referenceDensity_bounds`, `vp_bounds_long`, `transfer_g` proved.
- Prop 5 (`log_correction_of_pieces`): 21 leaves (§3: rowsBPlus_core, quadrows_bound, H_row_bound, transfer_through_change; §4: adiff_* x3, taylor_dzero_score, rowg_measurable_HDg, Bi_ei_small, taylor_remainder_bound, replace_bound, position_common_label, common_label_long, pairtotal_bound, dot_weight_long, active_and_omission_long, P0_sub_long_le, rows_abs_bound, conditional_second_moment, int_R_small).
- Prop 6 (`paths_of_section5`): ProofPaths decomposed (near_labels, paths_of_stopped proved); leaves in ProofPaths, LowMid and the frozen §5 pieces.
- Theorem 3 (`visit_law_dStar`): uses Theorem 1 (as in the paper); its own §6 leaves are cylinder_pair_kinematics, sum_cylinder_prob_geom, cylinder_row_le, pair_ustat_concentration.
- Statement changes this session (DEVLOG): `0 < C₁` along the Prop 5 chain; MidSpeedCountStatement widened; `4 ≤ C₀` in trajectory_constant_lower_bound. Open: det_expansion (differentiability of S, enlarged rows in ShiftGood) under L2 CRUX.
- Build options: `lake env lean` ignores the lakefile `autoImplicit = false`; regen.py and agent briefs now pass `-DautoImplicit=false -DrelaxedAutoImplicit=false`; a full scan found and fixed two files.

Resume notes (2026-12-17, session 2, Stage B checkpoint):
- Stage A: every rev4 node proved at standard axioms (Theorem 1, non-vacuity, Remark 7 incl. adjoint_solution_C2b); open only the unused A.I1.6, A.I6.7, A.I5.5 (Phase 4: prove or remove).
- Stage B: statements frozen (DECISIONS 2026-12-17; deviations D20-D24 in DEVLOG). MainTheoremLong.lean proves long_main_holds, paths_holds, log_correction_holds, visits_holds, fluct_holds from the pieces; all Stage B sorries sit at pieces (≈185). Next: L0 clerk sweeps per file, then provers by risk (H first: Prop 5 assembly and §4, §5 paths, §7 convergence, I7).

Resume notes (2026-12-17, session 2, late checkpoint):
- MILESTONE: rev4 Theorem 1 AND its non-vacuity are at standard axioms: `shortMainStatement_holds` and `shortMainNonVacuity_holds` depend on [propext, Classical.choice, Quot.sound] (checked after regen downstream of LocalIteration). The existence chain A.I5 (Glue, LocalFlow, LocalClass, LocalIteration incl. `exists_leFixedPoint`, Continuation) is fully proved.
- §5 Remark 7: Fluctuations (CLT via Mathlib) and FluctIncrement proved; Adjoint and FluctIdentity under provers (sorryAx of `fluctuation_clt_holds` comes only from them).
- Deferred, unused by rev4: A.I1.6 Osgood, A.I6.2 conditional Bernstein, A.I6.7 Khintchine, A.I5.5 `vp_solution_unique_on`. Phase 4: prove (if Stage B needs them) or remove with a DEVLOG entry.
- Stage B (rev3) Phase 2 started: foundation skeleton (defs B.1.12, B.1.13, B.2.8, B.I7.1; statement layer B.1.1, B.1.4, B.1.5, B.2.1, B.2.2) under a lean-prover; next, section groups §2–3, §4–5, §6–7 + I7; then auditor, lean-expert REVIEW, freeze.

Resume notes (2026-12-17, session 2, evening checkpoint):
- MILESTONE: `shortMainStatement_holds` (rev4 Theorem 1) depends on the standard axioms only (after regenerating stale oleans downstream of Infra/Probability/Entropy and S2Log/Bounds). Prop. 3 complete: Qfixed_poly_bound, Pfixed_flow_identity, fixed_bad_set (Qfixed uses the product rule for 𝔇_N(w_i w_j), DEVLOG). S1 dichotomy complete (q_r_asymp by occupation times, Occupation.lean).
- Merge policy (user, this session): after each verified batch push the branch and `HEAD:main` (plain push).
- Open: non-vacuity existence chain A.I5 (DECOMPOSED, notes/A.I5.md: Glue proved; LocalFlow, LocalClass under provers; LocalIteration incl. H `exists_leFixedPoint`, Continuation open); Remark 7 A.S5.9-11 (DECOMPOSED, notes/A.S5.9-11.md, 26 pieces); deferred/unused A.I1.6, A.I6.2, A.I6.7, and now A.I5.5 `vp_solution_unique_on` (non-vacuity glues at t = 0).
- Staleness: the mtime check misses oleans compiled before an upstream proof landed. Before trusting `#print axioms`, regenerate downstream of the module that changed (`harness/scripts/regen.py`); Phase 4 does a full `lake build`.
- Next: provers on A.I5 and §5 pieces; then Stage B skeleton (rev3), then Phase 4.

Resume notes (2026-12-16, session 2, checkpoint):
- Branch: session 2 works on `claude/inspiring-albattani-2p5tir` (fast-forward of `lean-formalisation-dev`); see DECISIONS.
- Closed this session (all axioms standard): eq:glz A.I6.4 (Rosenthal sum form, Gram kernel, steps); flows A.I1.1–A.I1.5 (GlobalSolution.lean, group, time-dependent, Gronwall dependence, differentiability/variation equation, dvFlow_approx); Liouville A.I2.4 (generalised Trotter/Shears; vlasovFlow_/particleFlow_measurePreserving), A.I2.5–A.I2.6; visits A.S4.3; shellKernel_sum; sweep items.
- Partial: A.S4.4 caps_bound split into clauses caps_P, caps_g, caps_g_tau, caps_centre, caps_centre_grad (open; need cutoff-kernel bounds, VP density bounds; flows now available).
- Deferred: A.I1.6 Osgood, A.I3.3 log-Lipschitz (unused).
- Bootstrap note: `apt-get install zstd` before scripts/bootstrap-lean.sh; then `lake exe cache get` (full) so any Mathlib module can be imported.
- Olean hygiene: agents regenerate oleans with `lake env lean -o ... -i ...`; after a batch, regenerate in dependency order (or `lake build` when no agent is editing) before `#print axioms`.

Resume notes (2026-12-16, end of session 1):
- Proved paper nodes (Stage A): rev4 Lemma 4 complete (A.S3.8–A.S3.13), eq:disjoint (A.S3.1), Pinsker (A.I6.8), Liouville pieces (A.I2.1 shears, A.I2.2 Trotter, A.I2.3 limit), §2 mesh and increment lemmas (A.S2.12–13). Ladder history in harness/ATTEMPTS.md.
- A.I6.4 (eq:glz) is at L2, decomposed by lean-expert into pieces without Talagrand (harness/notes/A.I6.4.md): next, L1 on each piece; glz_Z_sq_step may need a further split.
- Queue by risk: GLZ pieces; Liouville assembly A.I2.4–A.I2.6 (needs flows A.I1.1–A.I1.4); §2 deduction (bootstrap_step, sup_P_small_on_mesh, stopped_failure_prob_le, log_bound_of_fixed_time); §3 eq:force (needs bernstein_signed); §4 averaging (H); I3 potential estimates; I4 VP bounds incl. vp_field_apriori_bound (H); I5 existence last.
- Stage B (rev3) skeleton not started (after Stage A H nodes, PLAN §1).
- Session constraints met: cache.mathlib.org must stay allowed; provers use private scratch dirs /tmp/w_<node>; this session could not load .claude/agents (roles run as general-purpose agents with explicit models; a fresh session loads them natively).

Project folder: coulomb-cutoff-below-sqrtN/lean/ of cm612/derivationvlasovpoisson, branch lean-formalisation-dev.
Papers: ../Coulomb-cutoff-rev4.tex (short, "rev4"), ../Coulomb-cutoff-rev3.tex (long, "rev3").

| Node | Label | Lean name | File | Risk | State | Level | Attempts | Deviations | Note |
|---|---|---|---|---|---|---|---|---|---|
| A.I1.6 |  | ode_unique_of_logLipschitz | CoulombCutoff/Infra/Flow/Osgood.lean:28 | M | SKELETON | L0 | 0 |  |  |
| B.I7.7 |  | fournierGuillin_W1 | CoulombCutoff/Infra/Fluct/FournierGuillin.lean:55 | H | SKELETON | L0 | 0 |  |  |
| B.I7.4 |  | convergence_in_law_C | CoulombCutoff/Infra/Fluct/GaussianProcess.lean:70 | H | SKELETON | L0 | 0 |  |  |
| B.I7.4 |  | isGaussian_of_isGaussianProcessLaw | CoulombCutoff/Infra/Fluct/GaussianProcess.lean:94 | H | SKELETON | L0 | 0 |  |  |
| B.I7.4 |  | integral_eq_zero_of_forall_eval | CoulombCutoff/Infra/Fluct/GaussianProcess.lean:103 | H | SKELETON | L0 | 0 |  |  |
| B.I7.2 |  | hilbert_clt | CoulombCutoff/Infra/Fluct/HilbertCLT.lean:74 | H | SKELETON | L0 | 0 |  |  |
| B.I7.2 |  | hilbert_clt_pi | CoulombCutoff/Infra/Fluct/HilbertCLT.lean:93 | H | SKELETON | L0 | 0 |  |  |
| B.I7.1 |  | hNegPairing_fluctElement | CoulombCutoff/Infra/Fluct/Sobolev.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.I7.3 |  | kolmogorov_tightness | CoulombCutoff/Infra/Fluct/Tightness.lean:48 | H | SKELETON | L0 | 0 |  |  |
| A.I6.7 |  | khintchine_rademacher | CoulombCutoff/Infra/Probability/Khintchine.lean:21 | H | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | vp_solution_unique_on | CoulombCutoff/Infra/VP/SolutionOn.lean:97 | M | SKELETON | L0 | 0 |  |  |
| B.1.10 |  | bias_bound | CoulombCutoff/Long/S1Intro/Bias.lean:33 | M | SKELETON | L0 | 0 |  |  |
| B.1.7 |  | isLongDatum_of_decay_holder | CoulombCutoff/Long/S1Intro/DataCriterion.lean:39 | H | SKELETON | L0 | 0 |  |  |
| B.1.7 |  | integrable_rpow_of_moment | CoulombCutoff/Long/S1Intro/DataCriterion.lean:52 | H | SKELETON | L0 | 0 |  |  |
| B.1.6 |  | positive_isLongDatum | CoulombCutoff/Long/S1Intro/DataExamples.lean:49 | L | SKELETON | L0 | 0 |  |  |
| B.1.6 |  | gaussian_isLongDatum | CoulombCutoff/Long/S1Intro/DataExamples.lean:59 | L | SKELETON | L0 | 0 |  |  |
| B.1.12 |  | yExp_mem_Icc | CoulombCutoff/Long/S1Intro/Defs.lean:127 | L | SKELETON | L0 | 0 |  |  |
| B.1.12 |  | MLong_eq_lScale_rpow | CoulombCutoff/Long/S1Intro/Defs.lean:132 | L | SKELETON | L0 | 0 |  |  |
| B.1.12 |  | aZero_div_eq_alphaBeta | CoulombCutoff/Long/S1Intro/Defs.lean:137 | L | SKELETON | L0 | 0 |  |  |
| B.1.11 |  | dirac_notMem_hneg_of_le_three | CoulombCutoff/Long/S1Intro/DiracSobolev.lean:32 | M | SKELETON | L0 | 0 |  |  |
| B.1.11 |  | dirac_mem_hneg_of_three_lt | CoulombCutoff/Long/S1Intro/DiracSobolev.lean:37 | M | SKELETON | L0 | 0 |  |  |
| B.1.11 |  | dirac_memLp_hneg_iff | CoulombCutoff/Long/S1Intro/DiracSobolev.lean:42 | M | SKELETON | L0 | 0 |  |  |
| B.1.13 |  | linFluctFourier_zero | CoulombCutoff/Long/S1Intro/FluctDefs.lean:102 | L | SKELETON | L0 | 0 |  |  |
| B.1.13 |  | hNegPairing_linFluctElement | CoulombCutoff/Long/S7Fluct/PairingIdentity.lean | L | SKELETON | L0 | 0 |  |  |
| B.1.9 |  | manytests_bound | CoulombCutoff/Long/S1Intro/ManyTests.lean:29 | L | SKELETON | L0 | 0 |  |  |
| B.1.2 |  | remark2i_values | CoulombCutoff/Long/S1Intro/Remark2i.lean:37 | M | SKELETON | L0 | 0 |  |  |
| B.1.2 |  | remark2i_dispersion | CoulombCutoff/Long/S1Intro/Remark2i.lean:56 | M | SKELETON | L0 | 0 |  |  |
| B.1.3 |  | remark2ii_entropy | CoulombCutoff/Long/S1Intro/Remark2ii.lean:34 | M | SKELETON | L0 | 0 |  |  |
| B.1.14 |  | remark8_holds | CoulombCutoff/Long/S1Intro/Remark8.lean:86 | M | SKELETON | L0 | 0 |  |  |
| B.1.15 |  | remark9_upper | CoulombCutoff/Long/S1Intro/Remark9.lean:74 | H | SKELETON | L0 | 0 |  |  |
| B.1.15 |  | remark9_lower | CoulombCutoff/Long/S1Intro/Remark9.lean:90 | H | SKELETON | L0 | 0 |  |  |
| B.1.15 |  | remark9_lln | CoulombCutoff/Long/S1Intro/Remark9.lean:102 | H | SKELETON | L0 | 0 |  |  |
| B.1.16 |  | fewEntries_of_visits | CoulombCutoff/Long/S1Intro/VisitCorollary.lean:38 | L | SKELETON | L0 | 0 |  |  |
| B.1.16 |  | fewEntries_o_N | CoulombCutoff/Long/S1Intro/VisitCorollary.lean:52 | L | SKELETON | L0 | 0 |  |  |
| B.1.16 |  | visits_order_at_67_120 | CoulombCutoff/Long/S1Intro/VisitCorollary.lean:66 | L | SKELETON | L0 | 0 |  |  |
| B.2.6 |  | card_labelled_trees | CoulombCutoff/Long/S2Law/Cayley.lean:47 | M | SKELETON | L0 | 0 |  |  |
| B.2.6 |  | card_rooted_forests | CoulombCutoff/Long/S2Law/Cayley.lean:68 | M | SKELETON | L0 | 0 |  |  |
| B.2.7 |  | delete_greedy_card_prob | CoulombCutoff/Long/S2Law/DeleteAux.lean:160 | H | SKELETON | L0 | 0 |  |  |
| B.2.4 |  | disjoint_corollary_coinciding | CoulombCutoff/Long/S2Law/Disjoint.lean:208 | M | SKELETON | L0 | 0 |  |  |
| B.2.4 |  | tree_incident_sum_le | CoulombCutoff/Long/S2Law/Disjoint.lean:242 | M | SKELETON | L0 | 0 |  |  |
| B.2.5 |  | forest_lemma_general | CoulombCutoff/Long/S2Law/Forest.lean:46 | H | SKELETON | L0 | 0 |  |  |
| B.2.10 |  | UQ_eq_explicit | CoulombCutoff/Long/S2Law/LogDerivative.lean:198 | M | SKELETON | L0 | 0 |  |  |
| B.2.10 |  | canonical_decomposition | CoulombCutoff/Long/S2Law/LogDerivative.lean:218 | M | SKELETON | L0 | 0 |  |  |
| B.2.3 |  | remark7_holds | CoulombCutoff/Long/S2Law/Remark7.lean:31 | M | SKELETON | L0 | 0 |  |  |
| B.3.5 |  | bj_row_one | CoulombCutoff/Long/S3Shift/Bj.lean:77 | M | SKELETON | L0 | 0 |  |  |
| B.3.5 |  | bj_row_two_b | CoulombCutoff/Long/S3Shift/Bj.lean:91 | M | SKELETON | L0 | 0 |  |  |
| B.3.5 |  | bj_row_two_B | CoulombCutoff/Long/S3Shift/Bj.lean:106 | M | SKELETON | L0 | 0 |  |  |
| B.3.8 |  | det_expansion | CoulombCutoff/Long/S3Shift/Det.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.3.8 |  | hShift_integral_zero | CoulombCutoff/Long/S3Shift/Det.lean:90 | H | SKELETON | L0 | 0 |  |  |
| B.3.9 |  | H_row_bound | CoulombCutoff/Long/S3Shift/ExpLinear.lean:246 | H | SKELETON | L0 | 0 |  |  |
| B.3.9 |  | exp_linear_term_le | CoulombCutoff/Long/S3Shift/ExpLinear.lean:437 | H | SKELETON | L0 | 0 |  |  |
| B.3.6 |  | quadrows_bound | CoulombCutoff/Long/S3Shift/Quadrows.lean:31 | M | SKELETON | L0 | 0 |  |  |
| B.3.4 |  | rowsBPlus_core | CoulombCutoff/Long/S3Shift/RowsBAux.lean:149 | H | SKELETON | L0 | 0 |  |  |
| B.3.10 |  | transfer_through_change | CoulombCutoff/Long/S3Shift/Transfer.lean:37 | H | SKELETON | L0 | 0 |  |  |
| B.4.15 |  | adiff_tl_lipschitz | CoulombCutoff/Long/S4Pair/ADiffAux.lean:94 | M | SKELETON | L0 | 0 |  |  |
| B.4.15 |  | adiff_P_lipschitz | CoulombCutoff/Long/S4Pair/ADiffAux.lean:103 | M | SKELETON | L0 | 0 |  |  |
| B.4.15 |  | adiff_path_bound | CoulombCutoff/Long/S4Pair/ADiffAux.lean:113 | M | SKELETON | L0 | 0 |  |  |
| B.4.8 |  | active_and_omission_long | CoulombCutoff/Long/S4Pair/Active.lean:59 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pair_visits | CoulombCutoff/Long/S4Pair/BadPairs.lean:46 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pair_prob | CoulombCutoff/Long/S4Pair/BadPairs.lean:63 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pair_exponent | CoulombCutoff/Long/S4Pair/BadPairs.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pairs_count | CoulombCutoff/Long/S4Pair/BadPairs.lean:82 | H | SKELETON | L0 | 0 |  |  |
|  |  | shellKernelLong_sum | CoulombCutoff/Long/S4Pair/Cap.lean:47 |  | SKELETON | L0 | 0 |  |  |
| B.4.3 |  | cap_bound_long | CoulombCutoff/Long/S4Pair/Cap.lean:85 | H | SKELETON | L0 | 0 |  |  |
| B.4.12 |  | position_common_label | CoulombCutoff/Long/S4Pair/CommonLabel.lean:181 | H | SKELETON | L0 | 0 |  |  |
| B.4.12 |  | common_label_long | CoulombCutoff/Long/S4Pair/CommonLabel.lean:197 | H | SKELETON | L0 | 0 |  |  |
| B.4.2 |  | ei_row_bounds | CoulombCutoff/Long/S4Pair/Each.lean:39 | M | SKELETON | L0 | 0 |  |  |
| B.4.5 |  | pairtotal_bound | CoulombCutoff/Long/S4Pair/PairTotal.lean:34 | H | SKELETON | L0 | 0 |  |  |
| B.4.10 |  | P0_sub_long_le | CoulombCutoff/Long/S4Pair/R.lean:39 | H | SKELETON | L0 | 0 |  |  |
| B.4.10 |  | rows_abs_bound | CoulombCutoff/Long/S4Pair/R.lean:60 | H | SKELETON | L0 | 0 |  |  |
| B.4.10 |  | rowg_measurable_HDg | CoulombCutoff/Long/S4Pair/RAux.lean:165 | H | SKELETON | L0 | 0 |  |  |
| B.4.4 |  | rowg_bound | CoulombCutoff/Long/S4Pair/Rowg.lean:39 | M | SKELETON | L0 | 0 |  |  |
| B.4.13 |  | conditional_second_moment | CoulombCutoff/Long/S4Pair/SecondMoment.lean:70 | H | SKELETON | L0 | 0 |  |  |
| B.4.14 |  | int_R_small | CoulombCutoff/Long/S4Pair/ShortAverage.lean:75 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | taylor_remainder_bound | CoulombCutoff/Long/S4Pair/Taylor.lean:53 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | Bi_ei_small | CoulombCutoff/Long/S4Pair/Taylor.lean:206 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | replace_bound | CoulombCutoff/Long/S4Pair/Taylor.lean:220 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | taylor_dzero_score | CoulombCutoff/Long/S4Pair/TaylorAux.lean:99 | H | SKELETON | L0 | 0 |  |  |
| B.4.6 |  | visit_long | CoulombCutoff/Long/S4Pair/Visit.lean:39 | M | SKELETON | L0 | 0 |  |  |
|  |  | Nτr0sq_eq_one | CoulombCutoff/Long/S4Pair/Visit.lean:43 |  | SKELETON | L0 | 0 |  |  |
| B.4.9 |  | dot_weight_long | CoulombCutoff/Long/S4Pair/WeightDeriv.lean:63 | H | SKELETON | L0 | 0 |  |  |
| B.5.3 |  | tree_prob_le | CoulombCutoff/Long/S5Paths/Connectivity.lean:43 | M | SKELETON | L0 | 0 |  |  |
| B.5.3 |  | initial_components_small | CoulombCutoff/Long/S5Paths/Connectivity.lean:57 | M | SKELETON | L0 | 0 |  |  |
| B.5.2 |  | far_field_prob | CoulombCutoff/Long/S5Paths/FarField.lean:59 | M | SKELETON | L0 | 0 |  |  |
| B.5.2 |  | far_field_numerics | CoulombCutoff/Long/S5Paths/FarField.lean:63 | M | SKELETON | L0 | 0 |  |  |
| B.5.2 |  | far_field_kernel | CoulombCutoff/Long/S5Paths/FarField.lean:80 | M | SKELETON | L0 | 0 |  |  |
| B.5.2 |  | far_field_times | CoulombCutoff/Long/S5Paths/FarField.lean:102 | M | SKELETON | L0 | 0 |  |  |
| B.5.1 |  | group_motion | CoulombCutoff/Long/S5Paths/Group.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.5.4 |  | contact_speed_stable | CoulombCutoff/Long/S5Paths/Impulse.lean:42 | H | SKELETON | L0 | 0 |  |  |
| B.5.4 |  | impulse_of_speed | CoulombCutoff/Long/S5Paths/Impulse.lean:60 | H | SKELETON | L0 | 0 |  |  |
| B.5.4 |  | faster_contacts | CoulombCutoff/Long/S5Paths/Impulse.lean:82 | H | SKELETON | L0 | 0 |  |  |
| B.5.6 |  | mid_speed_count | CoulombCutoff/Long/S5Paths/LowMid.lean:57 | H | SKELETON | L0 | 0 |  |  |
| B.5.6 |  | low_mid_sum | CoulombCutoff/Long/S5Paths/LowMid.lean:63 | H | SKELETON | L0 | 0 |  |  |
| B.5.6 |  | low_mid_sum_ext | CoulombCutoff/Long/S5Paths/LowMid.lean:75 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_bound | CoulombCutoff/Long/S5Paths/Partner.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.5.7 |  | pathcount_of_partner | CoulombCutoff/Long/S5Paths/Pathcount.lean:48 | H | SKELETON | L0 | 0 |  |  |
| B.5.5 |  | pathtube_bound | CoulombCutoff/Long/S5Paths/Pathtube.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | visit_two_time | CoulombCutoff/Long/S5Paths/ProofPaths.lean:103 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | visit_close_time | CoulombCutoff/Long/S5Paths/ProofPaths.lean:122 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | visit_twice_of_two_time | CoulombCutoff/Long/S5Paths/ProofPaths.lean:135 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | multiplicity_ext_of_visit | CoulombCutoff/Long/S5Paths/ProofPaths.lean:196 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_impulse_of_estimates | CoulombCutoff/Long/S5Paths/ProofPaths.lean:246 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_of_impulse | CoulombCutoff/Long/S5Paths/ProofPaths.lean:260 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | paths_far_impulse | CoulombCutoff/Long/S5Paths/ProofPaths.lean:298 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | paths_stopped_of_impulse | CoulombCutoff/Long/S5Paths/ProofPaths.lean:431 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | slow_partners_excluded | CoulombCutoff/Long/S5Paths/SlowPartners.lean:66 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | slow_kernel_bounds | CoulombCutoff/Long/S5Paths/SlowPartners.lean:83 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | impulse_below_V | CoulombCutoff/Long/S5Paths/SlowPartners.lean:103 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | first_estimate | CoulombCutoff/Long/S5Paths/ThirdParticle.lean:99 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | multiplicity_bound | CoulombCutoff/Long/S5Paths/ThirdParticle.lean:121 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | second_estimate | CoulombCutoff/Long/S5Paths/ThirdParticle.lean:144 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | same_third_particle_bound | CoulombCutoff/Long/S5Paths/ProofPaths.lean:915 | H | SKELETON | L0 | 0 |  |  |
| B.6.5 |  | pair_ustat_concentration | CoulombCutoff/Long/S6Visits/Concentration.lean:150 | H | SKELETON | L0 | 0 |  |  |
| B.6.5 |  | cylinder_row_le | CoulombCutoff/Long/S6Visits/Concentration.lean:172 | H | SKELETON | L0 | 0 |  |  |
| B.6.3 |  | cylinder_pair_kinematics | CoulombCutoff/Long/S6Visits/Cylinders.lean:157 | H | SKELETON | L0 | 0 |  |  |
| B.6.7 |  | trajectory_cluster_events | CoulombCutoff/Long/S6Visits/Sharpness.lean:157 | H | SKELETON | L0 | 0 |  |  |
| B.6.7 |  | trajectory_constant_lower_bound | CoulombCutoff/Long/S6Visits/Sharpness.lean:319 | H | SKELETON | L0 | 0 |  |  |
| B.6.4 |  | sum_cylinder_prob_geom | CoulombCutoff/Long/S6Visits/SumProb.lean:78 | H | SKELETON | L0 | 0 |  |  |
| B.7.1 |  | adjoint_bounds | CoulombCutoff/Long/S7Fluct/Adjoint.lean:36 | H | SKELETON | L0 | 0 |  |  |
| B.7.1 |  | adjoint_unique | CoulombCutoff/Long/S7Fluct/Adjoint.lean:48 | H | SKELETON | L0 | 0 |  |  |
| B.7.1 |  | exists_adjointFamily | CoulombCutoff/Long/S7Fluct/Adjoint.lean:59 | H | SKELETON | L0 | 0 |  |  |
| B.7.5 |  | ball_count_bound | CoulombCutoff/Long/S7Fluct/BallCount.lean:92 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | shear_fluct_increment_moments | CoulombCutoff/Long/S7Fluct/Convergence.lean:90 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | linFluctPath_eq_unshearPath | CoulombCutoff/Long/S7Fluct/Convergence.lean:105 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | fluct_clt_fidi | CoulombCutoff/Long/S7Fluct/Convergence.lean:118 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | fluct_Y_path_limit | CoulombCutoff/Long/S7Fluct/Convergence.lean:158 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | fluct_limit_of_rate | CoulombCutoff/Long/S7Fluct/Convergence.lean:163 | H | SKELETON | L0 | 0 |  |  |
| B.7.6 |  | gaussian_majorant | CoulombCutoff/Long/S7Fluct/HighFreq.lean:46 | H | SKELETON | L0 | 0 |  |  |
| B.7.6 |  | high_frequency_bound | CoulombCutoff/Long/S7Fluct/HighFreq.lean:52 | H | SKELETON | L0 | 0 |  |  |
| B.7.6 |  | fluct_rate_mean_square | CoulombCutoff/Long/S7Fluct/HighFreq.lean:72 | H | SKELETON | L0 | 0 |  |  |
| B.7.2 |  | fluct_derivative_identity_long | CoulombCutoff/Long/S7Fluct/Identity.lean:37 | M | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | adjoint_signed_kernel | CoulombCutoff/Long/S7Fluct/Pairings.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | adjoint_shear_lipschitz | CoulombCutoff/Long/S7Fluct/Pairings.lean:80 | H | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | pairing_bounds_sqrtN | CoulombCutoff/Long/S7Fluct/Pairings.lean:92 | H | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | pairing_sup_bounds | CoulombCutoff/Long/S7Fluct/Pairings.lean:111 | H | SKELETON | L0 | 0 |  |  |
|  |  | memLp_fluctFourier | CoulombCutoff/Long/S7Fluct/Regularity.lean:43 |  | SKELETON | L0 | 0 |  |  |
| B.1.5 |  | continuous_fluctElement_time | CoulombCutoff/Long/S7Fluct/Regularity.lean:57 | H | SKELETON | L0 | 0 |  |  |
| B.1.5 |  | measurable_fluctPath | CoulombCutoff/Long/S7Fluct/Regularity.lean:71 | H | SKELETON | L0 | 0 |  |  |
| B.1.5 |  | aemeasurable_sup_fluct | CoulombCutoff/Long/S7Fluct/Regularity.lean:85 | H | SKELETON | L0 | 0 |  |  |
| B.7.3 |  | Zn_sub_Yn_bound | CoulombCutoff/Long/S7Fluct/Repeat.lean:34 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | continuous_hNegVShear_apply | CoulombCutoff/Long/S7Fluct/Shear.lean:148 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | continuous_linFluctElement_config | CoulombCutoff/Long/S7Fluct/Shear.lean:275 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | continuous_shearLinFluctPath_config | CoulombCutoff/Long/S7Fluct/Shear.lean:291 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | linFluctFourier_bounded | CoulombCutoff/Long/S7Fluct/ShearAux.lean:198 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | linFluctFourier_aestronglyMeasurable | CoulombCutoff/Long/S7Fluct/ShearAux.lean:209 | H | SKELETON | L0 | 0 |  |  |

## Fable log

| # | Node | Trigger | Outcome |
|---|---|---|---|
