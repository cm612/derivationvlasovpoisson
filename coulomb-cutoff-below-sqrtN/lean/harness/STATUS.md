# Status

Phase: 3 (proving). Phase 2 done 2026-12-16: skeleton of Stage A (setting, infrastructure I1–I6, rev4 §1–§5, statement layer, Challenge draft) compiles with open sorries; audited (5 auditor calls) and reviewed (lean-expert REVIEW); findings F1–F32 resolved (harness/REVIEW_FINDINGS.md); statements FROZEN (H5). Stage B (rev3) Phase 2 done 2026-12-17: skeleton (Long/, Infra/Fluct) audited (§1-§7 + I7), fixed (3 rounds) and reviewed (lean-expert REVIEW); findings G1-G52 resolved; Stage B statements FROZEN.
Counts: 36 open sorry declarations, 3986 proved, 415 files
Per-node attempt history: harness/ATTEMPTS.md. Refresh the table with `python3 harness/scripts/sorry_table.py --write harness/STATUS.md`.

## Checkpoint: 21 December 2026

This package is README **Part A** (both short rev4 and long rev3). Harness Stage B
below refers to long rev3, not README Part B (uncut Riesz). The counts above
track direct source placeholders, not transitive axiom dependencies.

- A clean replay of `scripts/audit-rev4.sh` confirmed the short main theorem,
  non-vacuity and fluctuation result with only the three standard axioms.
- Eight rev3 declarations were checked against pinned Lean and Mathlib with
  only the standard axioms: the positive-data example, numerical exponents,
  short-time dispersion, the power-integrability consequence of a moment,
  the three Dirac-mass Sobolev declarations, and `wd_exponent_gap`.
- The weight-derivative gap gives `15 L^{-κ/2}` for the product of the two weights.
  Two further Proposition 5 leaves now check with the standard axioms:
  `adiff_P_lipschitz` (on the closed time interval, with the old open-time
  helper statements preserved) and `smla2_primP_lip_fst` (uniform Lipschitz
  bound on the pair primitive). Proposition 5 and Proposition 6 still have
  unfinished dependencies.
- Further checked: `pairtotal_hQ_opNorm` (weighted Schur), which closes
  the transitive proof of `pairtotal_data_U`; `smla2_expand` and
  `smla2_vel_kernel` (variance expansion and integrability of its velocity
  kernel); `linFluctFourier_zero` (initial-time adjoint identity).
- The many-tests inequality is now proved conditionally on the rev3 main
  theorem, with a standard-axiom audit of the conditional result. Its
  unconditional wrapper inherits the existing gaps of the main theorem.
- The negative-time score estimate now checks by time reflection
  (`PairEnv.measGN_score_neg`). The second-moment proof now has its finite
  subfamily probability transfer and almost-everywhere differentiability
  of the primitive in its first variable (`smla2_glz_sub`,
  `smla2_primP_ae_diff_fst`).
- The shell-wise gradient bound `shell_grad_long` and small mean of the
  velocity kernel `smla2_vel_mean_bound` now check without extra axioms.
  The shell proof retains the closed visit predicate; a path avoiding
  the closed balls has a uniform positive gap on the compact time interval.
- The centred velocity Gram estimate `smla2_vel_H1` and weighted-row estimate
  `weight_row_sum_long` now check without extra axioms. The latter splits
  already-centred shell primitives, concentrates the whole far row, then
  bounds the omitted-column loss.
- `ShortAverageTube` and `ShortAverageDelete` check the reference block-start
  encounter mass and sparse graph at the deterministic block start, including
  blocks extending past the stop. This is infrastructure for `int_R_small`,
  which remains open (transfer to the actual law and time/shell integration).
- `ShortAverageTransfer` now transfers deterministic block-start sparsity to
  the actual particle law up to the likelihood stop and unions over the
  canonical mesh with a polynomially small error, all at standard axioms.
  The deterministic encounter comparison and shell/time integration remain open.
- The long weight derivative `weightDeriv_abs_long` now checks with
  standard axioms as stated, using moving-window differentiation and an
  endpoint bound integrated into the fixed-time event. Together with the
  row estimate and scale gap this closes the weight-derivative subassembly.
- `ADiffHelpers` contains checked co-moving parameter increment and shifted
  acceleration bounds through the cutoff transition, without bounded absolute
  velocities. The constants still need polynomial specialization and the
  full correction derivative requires its own bound. `adiff_path_bound`
  therefore remains open.
- The unused `vp_solution_unique_on` is stated for arbitrary solutions in a
  weaker class than the available weighted-data uniqueness result. It is
  not used by the scoped rev4 audit; no general uniqueness claim is made here.

### Historical resume notes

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
| B.I7.1 |  | hNegPairing_fluctElement | CoulombCutoff/Infra/Fluct/Sobolev.lean:67 | H | SKELETON | L0 | 0 |  |  |
| A.I6.7 |  | khintchine_rademacher | CoulombCutoff/Infra/Probability/Khintchine.lean:21 | H | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | vp_solution_unique_on | CoulombCutoff/Infra/VP/SolutionOn.lean:97 | M | SKELETON | L0 | 0 |  |  |
| B.1.10 |  | bias_bound | CoulombCutoff/Long/S1Intro/Bias.lean:33 | M | SKELETON | L0 | 0 |  |  |
| B.1.7 |  | isLongDatum_of_decay_holder | CoulombCutoff/Long/S1Intro/DataCriterion.lean:40 | H | SKELETON | L0 | 0 |  |  |
| B.1.6 |  | gaussian_isLongDatum | CoulombCutoff/Long/S1Intro/DataExamples.lean:108 | L | SKELETON | L0 | 0 |  |  |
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
| B.2.4 |  | disjoint_corollary_coinciding | CoulombCutoff/Long/S2Law/Disjoint.lean:208 | M | SKELETON | L0 | 0 |  |  |
| B.2.4 |  | tree_incident_sum_le | CoulombCutoff/Long/S2Law/Disjoint.lean:242 | M | SKELETON | L0 | 0 |  |  |
| B.2.3 |  | remark7_holds | CoulombCutoff/Long/S2Law/Remark7.lean:31 | M | SKELETON | L0 | 0 |  |  |
| B.4.15 |  | adiff_path_bound | CoulombCutoff/Long/S4Pair/ADiffAux.lean:381 | M | SKELETON | L0 | 0 |  |  |
|  |  | cap_centre_differentiable_long | CoulombCutoff/Long/S4Pair/Cap.lean:655 |  | SKELETON | L0 | 0 |  |  |
| B.4.14 |  | int_R_small | CoulombCutoff/Long/S4Pair/ShortAverage.lean:76 | H | SKELETON | L0 | 0 |  |  |
| B.5.6 |  | low_mid_sum | CoulombCutoff/Long/S5Paths/LowMid.lean:417 | H | SKELETON | L0 | 0 |  |  |
| B.5.6 |  | low_mid_sum_ext | CoulombCutoff/Long/S5Paths/LowMid.lean:429 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_bound | CoulombCutoff/Long/S5Paths/Partner.lean:49 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_excluded | CoulombCutoff/Long/S5Paths/ProofPathsLeafProb.lean:236 | H | SKELETON | L0 | 0 |  |  |
| B.5.8 |  | partner_impulse_one | CoulombCutoff/Long/S5Paths/ProofPathsLeafProb.lean:300 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | paths_far_impulse_det | CoulombCutoff/Long/S5Paths/ProofPathsLeafProb.lean:381 | H | SKELETON | L0 | 0 |  |  |
| B.5.11 |  | paths_bootstrap_det | CoulombCutoff/Long/S5Paths/ProofPathsLeafProb.lean:430 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | slow_kernel_bounds | CoulombCutoff/Long/S5Paths/SlowPartners.lean:528 | H | SKELETON | L0 | 0 |  |  |
| B.5.9 |  | impulse_pair_dom | CoulombCutoff/Long/S5Paths/SlowPartners.lean:708 | H | SKELETON | L0 | 0 |  |  |
| B.6.7 |  | trajectory_cluster_events | CoulombCutoff/Long/S6Visits/Sharpness.lean:157 | H | SKELETON | L0 | 0 |  |  |
| B.6.7 |  | trajectory_constant_lower_bound | CoulombCutoff/Long/S6Visits/Sharpness.lean:319 | H | SKELETON | L0 | 0 |  |  |
| B.7.3 |  | fluct_correction | CoulombCutoff/Long/S7Fluct/Repeat.lean:50 | H | SKELETON | L0 | 0 |  |  |

## Fable log

| # | Node | Trigger | Outcome |
|---|---|---|---|
