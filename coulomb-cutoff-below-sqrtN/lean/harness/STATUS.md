# Status

Phase: 3 (proving). Phase 2 done 2026-12-16: skeleton of Stage A (setting, infrastructure I1–I6, rev4 §1–§5, statement layer, Challenge draft) compiles with open sorries; audited (5 auditor calls) and reviewed (lean-expert REVIEW); findings F1–F32 resolved (harness/REVIEW_FINDINGS.md); statements FROZEN (H5). Stage B (rev3) Phase 2 done 2026-12-17: skeleton (Long/, Infra/Fluct) audited (§1-§7 + I7), fixed (3 rounds) and reviewed (lean-expert REVIEW); findings G1-G52 resolved; Stage B statements FROZEN.
Counts: 188 open sorry declarations, 1622 proved, 256 files
Per-node attempt history: harness/ATTEMPTS.md. Refresh the table with `python3 harness/scripts/sorry_table.py --write harness/STATUS.md`.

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
| B.I7.2 |  | hNeg_separableSpace | CoulombCutoff/Infra/Fluct/HilbertCLT.lean:56 | H | SKELETON | L0 | 0 |  |  |
| B.I7.2 |  | hilbert_clt | CoulombCutoff/Infra/Fluct/HilbertCLT.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.I7.2 |  | hilbert_clt_pi | CoulombCutoff/Infra/Fluct/HilbertCLT.lean:86 | H | SKELETON | L0 | 0 |  |  |
| B.I7.6 |  | hoeffding_sum | CoulombCutoff/Infra/Fluct/Hoeffding.lean:36 | L | SKELETON | L0 | 0 |  |  |
| B.I7.6 |  | hoeffding_sum_abs | CoulombCutoff/Infra/Fluct/Hoeffding.lean:46 | L | SKELETON | L0 | 0 |  |  |
| B.I7.1 |  | hNegPairing_fluctElement | CoulombCutoff/Infra/Fluct/Sobolev.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.I7.1 |  | phaseFourierMeasure_map_xShear | CoulombCutoff/Infra/Fluct/Sobolev.lean:77 | H | SKELETON | L0 | 0 |  |  |
| B.I7.1 |  | shear_continuous_on_HNeg | CoulombCutoff/Infra/Fluct/Sobolev.lean:86 | H | SKELETON | L0 | 0 |  |  |
| B.I7.3 |  | kolmogorov_tightness | CoulombCutoff/Infra/Fluct/Tightness.lean:47 | H | SKELETON | L0 | 0 |  |  |
| B.I7.3 |  | isTightMeasureSet_of_tendstoInDistribution | CoulombCutoff/Infra/Fluct/Tightness.lean:65 | H | SKELETON | L0 | 0 |  |  |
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
| B.1.13 |  | hNegPairing_linFluctElement | CoulombCutoff/Long/S1Intro/FluctDefs.lean:112 | L | SKELETON | L0 | 0 |  |  |
| B.1.9 |  | manytests_bound | CoulombCutoff/Long/S1Intro/ManyTests.lean:29 | L | SKELETON | L0 | 0 |  |  |
| B.1.2 |  | remark2i_values | CoulombCutoff/Long/S1Intro/Remark2i.lean:37 | M | SKELETON | L0 | 0 |  |  |
| B.1.2 |  | remark2i_dispersion | CoulombCutoff/Long/S1Intro/Remark2i.lean:56 | M | SKELETON | L0 | 0 |  |  |
| B.1.3 |  | remark2ii_entropy | CoulombCutoff/Long/S1Intro/Remark2ii.lean:34 | M | SKELETON | L0 | 0 |  |  |
| B.1.14 |  | remark8_holds | CoulombCutoff/Long/S1Intro/Remark8.lean:86 | M | SKELETON | L0 | 0 |  |  |
| B.1.15 |  | remark9_upper | CoulombCutoff/Long/S1Intro/Remark9.lean:74 | H | SKELETON | L0 | 0 |  |  |
| B.1.15 |  | remark9_lower | CoulombCutoff/Long/S1Intro/Remark9.lean:90 | H | SKELETON | L0 | 0 |  |  |
| B.1.15 |  | remark9_lln | CoulombCutoff/Long/S1Intro/Remark9.lean:102 | H | SKELETON | L0 | 0 |  |  |
| B.1.8 |  | return_from_g_to_f | CoulombCutoff/Long/S1Intro/Vacuum.lean:63 | H | SKELETON | L0 | 0 |  |  |
| B.1.8 |  | tv_of_likelihood | CoulombCutoff/Long/S1Intro/Vacuum.lean:87 | H | SKELETON | L0 | 0 |  |  |
| B.1.8 |  | IsLongDatum.continuous_fin | CoulombCutoff/Long/S1Intro/Vacuum.lean:101 | H | SKELETON | L0 | 0 |  |  |
| B.1.8 |  | IsCutoffKernel.nonneg_const | CoulombCutoff/Long/S1Intro/Vacuum.lean:107 | H | SKELETON | L0 | 0 |  |  |
| B.1.16 |  | fewEntries_of_visits | CoulombCutoff/Long/S1Intro/VisitCorollary.lean:38 | L | SKELETON | L0 | 0 |  |  |
| B.1.16 |  | fewEntries_o_N | CoulombCutoff/Long/S1Intro/VisitCorollary.lean:52 | L | SKELETON | L0 | 0 |  |  |
| B.1.16 |  | visits_order_at_67_120 | CoulombCutoff/Long/S1Intro/VisitCorollary.lean:66 | L | SKELETON | L0 | 0 |  |  |
| B.2.9 |  | vp_bounds_long | CoulombCutoff/Long/S2Law/Bounds.lean:82 | H | SKELETON | L0 | 0 |  |  |
| B.2.9 |  | weight_bound | CoulombCutoff/Long/S2Law/Bounds.lean:91 | H | SKELETON | L0 | 0 |  |  |
| B.2.6 |  | card_labelled_trees | CoulombCutoff/Long/S2Law/Cayley.lean:38 | M | SKELETON | L0 | 0 |  |  |
| B.2.6 |  | card_rooted_forests | CoulombCutoff/Long/S2Law/Cayley.lean:51 | M | SKELETON | L0 | 0 |  |  |
| B.2.6 |  | card_forests_le | CoulombCutoff/Long/S2Law/Cayley.lean:59 | M | SKELETON | L0 | 0 |  |  |
| B.2.14 |  | bernstein_convention | CoulombCutoff/Long/S2Law/Conventions.lean:89 | L | SKELETON | L0 | 0 |  |  |
| B.2.14 |  | glz_convention | CoulombCutoff/Long/S2Law/Conventions.lean:101 | L | SKELETON | L0 | 0 |  |  |
| B.2.12 |  | exists_isMollifier | CoulombCutoff/Long/S2Law/Deduction.lean:50 | H | SKELETON | L0 | 0 |  |  |
| B.2.12 |  | long_deduction | CoulombCutoff/Long/S2Law/Deduction.lean:54 | H | SKELETON | L0 | 0 |  |  |
| B.2.7 |  | delete_lemma | CoulombCutoff/Long/S2Law/Delete.lean:38 | H | SKELETON | L0 | 0 |  |  |
| B.2.7 |  | delete_lemma_symmetric | CoulombCutoff/Long/S2Law/Delete.lean:55 | H | SKELETON | L0 | 0 |  |  |
| B.2.4 |  | disjoint_lemma | CoulombCutoff/Long/S2Law/Disjoint.lean:48 | M | SKELETON | L0 | 0 |  |  |
| B.2.4 |  | disjoint_corollary | CoulombCutoff/Long/S2Law/Disjoint.lean:70 | M | SKELETON | L0 | 0 |  |  |
| B.2.4 |  | disjoint_corollary_coinciding | CoulombCutoff/Long/S2Law/Disjoint.lean:93 | M | SKELETON | L0 | 0 |  |  |
| B.2.4 |  | tree_incident_sum_le | CoulombCutoff/Long/S2Law/Disjoint.lean:117 | M | SKELETON | L0 | 0 |  |  |
| B.2.5 |  | forest_lemma | CoulombCutoff/Long/S2Law/Forest.lean:43 | H | SKELETON | L0 | 0 |  |  |
| B.2.5 |  | forest_lemma_general | CoulombCutoff/Long/S2Law/Forest.lean:60 | H | SKELETON | L0 | 0 |  |  |
| B.2.10 |  | logRatio_deriv_long | CoulombCutoff/Long/S2Law/LogDerivative.lean:59 | M | SKELETON | L0 | 0 |  |  |
| B.2.10 |  | UQ_eq_explicit | CoulombCutoff/Long/S2Law/LogDerivative.lean:78 | M | SKELETON | L0 | 0 |  |  |
| B.2.10 |  | canonical_decomposition | CoulombCutoff/Long/S2Law/LogDerivative.lean:98 | M | SKELETON | L0 | 0 |  |  |
| B.2.11 |  | largecost_inequalities | CoulombCutoff/Long/S2Law/Parameters.lean:44 | H | SKELETON | L0 | 0 |  |  |
| B.2.11 |  | occupation_prob_le | CoulombCutoff/Long/S2Law/Parameters.lean:65 | H | SKELETON | L0 | 0 |  |  |
| B.2.8 |  | exists_mollifierConstant | CoulombCutoff/Long/S2Law/ReferenceDensity.lean:90 | H | SKELETON | L0 | 0 |  |  |
| B.2.8 |  | referenceDensity_bounds | CoulombCutoff/Long/S2Law/ReferenceDensity.lean:110 | H | SKELETON | L0 | 0 |  |  |
| B.2.3 |  | remark7_holds | CoulombCutoff/Long/S2Law/Remark7.lean:31 | M | SKELETON | L0 | 0 |  |  |
| B.2.13 |  | transfer_g | CoulombCutoff/Long/S2Law/Transfer.lean:29 | L | SKELETON | L0 | 0 |  |  |
| B.3.5 |  | bj_row_bounds | CoulombCutoff/Long/S3Shift/Bj.lean:38 | M | SKELETON | L0 | 0 |  |  |
| B.3.3 |  | shift_domination | CoulombCutoff/Long/S3Shift/Defs.lean:131 | M | SKELETON | L0 | 0 |  |  |
| B.3.3 |  | dPair_transport | CoulombCutoff/Long/S3Shift/Defs.lean:159 | M | SKELETON | L0 | 0 |  |  |
| B.3.8 |  | det_expansion | CoulombCutoff/Long/S3Shift/Det.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.3.8 |  | hShift_integral_zero | CoulombCutoff/Long/S3Shift/Det.lean:90 | H | SKELETON | L0 | 0 |  |  |
| B.3.9 |  | hShift_dominated | CoulombCutoff/Long/S3Shift/ExpLinear.lean:86 | H | SKELETON | L0 | 0 |  |  |
| B.3.9 |  | H_row_bound | CoulombCutoff/Long/S3Shift/ExpLinear.lean:104 | H | SKELETON | L0 | 0 |  |  |
| B.3.9 |  | shiftImage_of_good | CoulombCutoff/Long/S3Shift/ExpLinear.lean:126 | H | SKELETON | L0 | 0 |  |  |
| B.3.9 |  | H_diag_bound | CoulombCutoff/Long/S3Shift/ExpLinear.lean:150 | H | SKELETON | L0 | 0 |  |  |
| B.3.9 |  | exp_linear_term_le | CoulombCutoff/Long/S3Shift/ExpLinear.lean:163 | H | SKELETON | L0 | 0 |  |  |
| B.3.7 |  | velocityChange_exists | CoulombCutoff/Long/S3Shift/Inverse.lean:58 | H | SKELETON | L0 | 0 |  |  |
| B.3.2 |  | visit_projection_long | CoulombCutoff/Long/S3Shift/Projection.lean:29 | M | SKELETON | L0 | 0 |  |  |
| B.3.6 |  | quadrows_bound | CoulombCutoff/Long/S3Shift/Quadrows.lean:31 | M | SKELETON | L0 | 0 |  |  |
| B.3.4 |  | rowsB_bound | CoulombCutoff/Long/S3Shift/RowsB.lean:37 | H | SKELETON | L0 | 0 |  |  |
| B.3.10 |  | transfer_through_change | CoulombCutoff/Long/S3Shift/Transfer.lean:37 | H | SKELETON | L0 | 0 |  |  |
| B.3.1 |  | two_time_integral_long | CoulombCutoff/Long/S3Shift/Two.lean:38 | H | SKELETON | L0 | 0 |  |  |
| B.4.15 |  | P_locally_lipschitz | CoulombCutoff/Long/S4Pair/ADiff.lean:73 | M | SKELETON | L0 | 0 |  |  |
| B.4.8 |  | active_and_omission_long | CoulombCutoff/Long/S4Pair/Active.lean:59 | H | SKELETON | L0 | 0 |  |  |
| B.2.1 |  | log_correction_of_pieces | CoulombCutoff/Long/S4Pair/Assembly.lean:54 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pair_visits | CoulombCutoff/Long/S4Pair/BadPairs.lean:46 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pair_prob | CoulombCutoff/Long/S4Pair/BadPairs.lean:63 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pair_exponent | CoulombCutoff/Long/S4Pair/BadPairs.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.4.7 |  | bad_pairs_count | CoulombCutoff/Long/S4Pair/BadPairs.lean:82 | H | SKELETON | L0 | 0 |  |  |
|  |  | shellKernelLong_sum | CoulombCutoff/Long/S4Pair/Cap.lean:47 |  | SKELETON | L0 | 0 |  |  |
| B.4.3 |  | cap_bound_long | CoulombCutoff/Long/S4Pair/Cap.lean:85 | H | SKELETON | L0 | 0 |  |  |
| B.4.12 |  | pair_derivative | CoulombCutoff/Long/S4Pair/CommonLabel.lean:36 | H | SKELETON | L0 | 0 |  |  |
| B.4.12 |  | position_common_label | CoulombCutoff/Long/S4Pair/CommonLabel.lean:62 | H | SKELETON | L0 | 0 |  |  |
| B.4.12 |  | common_label_long | CoulombCutoff/Long/S4Pair/CommonLabel.lean:78 | H | SKELETON | L0 | 0 |  |  |
| B.4.2 |  | ei_row_bounds | CoulombCutoff/Long/S4Pair/Each.lean:39 | M | SKELETON | L0 | 0 |  |  |
| B.4.5 |  | pairtotal_bound | CoulombCutoff/Long/S4Pair/PairTotal.lean:34 | H | SKELETON | L0 | 0 |  |  |
| B.4.10 |  | P0_sub_long_le | CoulombCutoff/Long/S4Pair/R.lean:38 | H | SKELETON | L0 | 0 |  |  |
| B.4.10 |  | rows_abs_bound | CoulombCutoff/Long/S4Pair/R.lean:59 | H | SKELETON | L0 | 0 |  |  |
| B.4.10 |  | goodSet_maximal | CoulombCutoff/Long/S4Pair/R.lean:76 | H | SKELETON | L0 | 0 |  |  |
| B.4.10 |  | Rlong_nonneg | CoulombCutoff/Long/S4Pair/R.lean:80 | H | SKELETON | L0 | 0 |  |  |
| B.4.1 |  | ei_decomposition | CoulombCutoff/Long/S4Pair/Res.lean:46 | M | SKELETON | L0 | 0 |  |  |
| B.4.4 |  | rowg_bound | CoulombCutoff/Long/S4Pair/Rowg.lean:39 | M | SKELETON | L0 | 0 |  |  |
| B.4.13 |  | conditional_second_moment | CoulombCutoff/Long/S4Pair/SecondMoment.lean:70 | H | SKELETON | L0 | 0 |  |  |
| B.4.14 |  | int_R_small | CoulombCutoff/Long/S4Pair/ShortAverage.lean:75 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | taylor_remainder_bound | CoulombCutoff/Long/S4Pair/Taylor.lean:52 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | taylor_identity | CoulombCutoff/Long/S4Pair/Taylor.lean:57 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | Bi_ei_small | CoulombCutoff/Long/S4Pair/Taylor.lean:77 | H | SKELETON | L0 | 0 |  |  |
| B.4.11 |  | replace_bound | CoulombCutoff/Long/S4Pair/Taylor.lean:91 | H | SKELETON | L0 | 0 |  |  |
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
| B.5.6 |  | mid_speed_count | CoulombCutoff/Long/S5Paths/LowMid.lean:55 | H | SKELETON | L0 | 0 |  |  |
| B.5.6 |  | low_mid_sum | CoulombCutoff/Long/S5Paths/LowMid.lean:61 | H | SKELETON | L0 | 0 |  |  |
| B.5.6 |  | low_mid_sum_ext | CoulombCutoff/Long/S5Paths/LowMid.lean:73 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_bound | CoulombCutoff/Long/S5Paths/Partner.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.5.7 |  | pathcount_of_partner | CoulombCutoff/Long/S5Paths/Pathcount.lean:48 | H | SKELETON | L0 | 0 |  |  |
| B.5.5 |  | pathtube_bound | CoulombCutoff/Long/S5Paths/Pathtube.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | visit_twice | CoulombCutoff/Long/S5Paths/ProofPaths.lean:68 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | near_labels | CoulombCutoff/Long/S5Paths/ProofPaths.lean:84 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | multiplicity_ext_bound | CoulombCutoff/Long/S5Paths/ProofPaths.lean:109 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_of_estimates | CoulombCutoff/Long/S5Paths/ProofPaths.lean:124 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | paths_of_pathcount | CoulombCutoff/Long/S5Paths/ProofPaths.lean:132 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | slow_partners_excluded | CoulombCutoff/Long/S5Paths/SlowPartners.lean:66 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | slow_kernel_bounds | CoulombCutoff/Long/S5Paths/SlowPartners.lean:83 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | impulse_below_V | CoulombCutoff/Long/S5Paths/SlowPartners.lean:103 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | first_estimate | CoulombCutoff/Long/S5Paths/ThirdParticle.lean:99 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | multiplicity_bound | CoulombCutoff/Long/S5Paths/ThirdParticle.lean:121 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | second_estimate | CoulombCutoff/Long/S5Paths/ThirdParticle.lean:144 | H | SKELETON | L0 | 0 |  |  |
| B.5.10 |  | same_third_particle_bound | CoulombCutoff/Long/S5Paths/ThirdParticle.lean:167 | H | SKELETON | L0 | 0 |  |  |
| B.6.8 |  | visit_law_dStar | CoulombCutoff/Long/S6Visits/Assembly.lean:48 |  | SKELETON | L0 | 0 |  |  |
| B.6.5 |  | pair_count_exponents | CoulombCutoff/Long/S6Visits/Concentration.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.6.5 |  | pair_count_concentration | CoulombCutoff/Long/S6Visits/Concentration.lean:59 | H | SKELETON | L0 | 0 |  |  |
| B.6.5 |  | pair_count_sum | CoulombCutoff/Long/S6Visits/Concentration.lean:81 | H | SKELETON | L0 | 0 |  |  |
| B.6.5 |  | extra_count_concentration | CoulombCutoff/Long/S6Visits/Concentration.lean:108 | H | SKELETON | L0 | 0 |  |  |
| B.6.5 |  | extra_count_sum | CoulombCutoff/Long/S6Visits/Concentration.lean:129 | H | SKELETON | L0 | 0 |  |  |
| B.6.3 |  | cylinder_tests | CoulombCutoff/Long/S6Visits/Cylinders.lean:88 | H | SKELETON | L0 | 0 |  |  |
| B.6.1 |  | flux_finite | CoulombCutoff/Long/S6Visits/Flux.lean:36 | M | SKELETON | L0 | 0 |  |  |
| B.6.1 |  | collisionIntegrand_integrable | CoulombCutoff/Long/S6Visits/Flux.lean:48 | M | SKELETON | L0 | 0 |  |  |
| B.6.6 |  | visit_grid | CoulombCutoff/Long/S6Visits/Grid.lean:38 | M | SKELETON | L0 | 0 |  |  |
| B.6.6 |  | visit_grid_monotone | CoulombCutoff/Long/S6Visits/Grid.lean:48 | M | SKELETON | L0 | 0 |  |  |
| B.6.2 |  | visit_parameters | CoulombCutoff/Long/S6Visits/Parameters.lean:35 | M | SKELETON | L0 | 0 |  |  |
| B.6.2 |  | dStar_eq_rpow | CoulombCutoff/Long/S6Visits/Parameters.lean:45 | M | SKELETON | L0 | 0 |  |  |
| B.6.7 |  | trajectory_lower_bound | CoulombCutoff/Long/S6Visits/Sharpness.lean:45 | H | SKELETON | L0 | 0 |  |  |
| B.6.7 |  | trajectory_constant_lower_bound | CoulombCutoff/Long/S6Visits/Sharpness.lean:62 | H | SKELETON | L0 | 0 |  |  |
| B.6.4 |  | sum_cylinder_prob | CoulombCutoff/Long/S6Visits/SumProb.lean:43 | H | SKELETON | L0 | 0 |  |  |
| B.6.4 |  | endpoint_prob_le | CoulombCutoff/Long/S6Visits/SumProb.lean:60 | H | SKELETON | L0 | 0 |  |  |
| B.6.4 |  | slow_prob_le | CoulombCutoff/Long/S6Visits/SumProb.lean:71 | H | SKELETON | L0 | 0 |  |  |
| B.7.1 |  | adjoint_bounds | CoulombCutoff/Long/S7Fluct/Adjoint.lean:36 | H | SKELETON | L0 | 0 |  |  |
| B.7.1 |  | adjoint_unique | CoulombCutoff/Long/S7Fluct/Adjoint.lean:48 | H | SKELETON | L0 | 0 |  |  |
| B.7.1 |  | exists_adjointFamily | CoulombCutoff/Long/S7Fluct/Adjoint.lean:59 | H | SKELETON | L0 | 0 |  |  |
| B.7.5 |  | rStar_exponents | CoulombCutoff/Long/S7Fluct/BallCount.lean:40 | H | SKELETON | L0 | 0 |  |  |
| B.7.5 |  | ball_count_bound | CoulombCutoff/Long/S7Fluct/BallCount.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | shear_fluct_increment_moments | CoulombCutoff/Long/S7Fluct/Convergence.lean:90 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | linFluctPath_eq_unshearPath | CoulombCutoff/Long/S7Fluct/Convergence.lean:105 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | fluct_clt_fidi | CoulombCutoff/Long/S7Fluct/Convergence.lean:118 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | fluct_Y_path_limit | CoulombCutoff/Long/S7Fluct/Convergence.lean:158 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | fluct_limit_of_rate | CoulombCutoff/Long/S7Fluct/Convergence.lean:163 | H | SKELETON | L0 | 0 |  |  |
| B.7.6 |  | gaussian_majorant | CoulombCutoff/Long/S7Fluct/HighFreq.lean:46 | H | SKELETON | L0 | 0 |  |  |
| B.7.6 |  | high_frequency_bound | CoulombCutoff/Long/S7Fluct/HighFreq.lean:52 | H | SKELETON | L0 | 0 |  |  |
| B.7.6 |  | fluct_rate_mean_square | CoulombCutoff/Long/S7Fluct/HighFreq.lean:72 | H | SKELETON | L0 | 0 |  |  |
| B.7.6 |  | rate_exponent_inequality | CoulombCutoff/Long/S7Fluct/HighFreq.lean:89 | H | SKELETON | L0 | 0 |  |  |
| B.7.2 |  | fluct_derivative_identity_long | CoulombCutoff/Long/S7Fluct/Identity.lean:37 | M | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | adjoint_signed_kernel | CoulombCutoff/Long/S7Fluct/Pairings.lean:67 | H | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | adjoint_shear_lipschitz | CoulombCutoff/Long/S7Fluct/Pairings.lean:80 | H | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | pairing_bounds_sqrtN | CoulombCutoff/Long/S7Fluct/Pairings.lean:92 | H | SKELETON | L0 | 0 |  |  |
| B.7.4 |  | pairing_sup_bounds | CoulombCutoff/Long/S7Fluct/Pairings.lean:111 | H | SKELETON | L0 | 0 |  |  |
| B.1.5 |  | fluct_regularity | CoulombCutoff/Long/S7Fluct/Regularity.lean:38 | H | SKELETON | L0 | 0 |  |  |
| B.7.3 |  | Zn_sub_Yn_bound | CoulombCutoff/Long/S7Fluct/Repeat.lean:34 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | hNegVShear_clm | CoulombCutoff/Long/S7Fluct/Shear.lean:94 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | exists_unshear_clm | CoulombCutoff/Long/S7Fluct/Shear.lean:100 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | linFluctElement_eq_hNegVShear | CoulombCutoff/Long/S7Fluct/Shear.lean:107 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | measurable_linFluctElement | CoulombCutoff/Long/S7Fluct/Shear.lean:119 | H | SKELETON | L0 | 0 |  |  |
| B.7.7 |  | measurable_shearLinFluctPath | CoulombCutoff/Long/S7Fluct/Shear.lean:129 | H | SKELETON | L0 | 0 |  |  |

## Fable log

| # | Node | Trigger | Outcome |
|---|---|---|---|
