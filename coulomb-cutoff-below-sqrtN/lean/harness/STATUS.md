# Status

Phase: 3 (proving). Phase 2 done 2026-12-16: skeleton of Stage A (setting, infrastructure I1–I6, rev4 §1–§5, statement layer, Challenge draft) compiles with open sorries; audited (5 auditor calls) and reviewed (lean-expert REVIEW); findings F1–F32 resolved (harness/REVIEW_FINDINGS.md); statements FROZEN (H5). Stage B (rev3) skeleton not started.
Counts: 59 open sorry declarations, 904 proved, 129 files
Per-node attempt history: harness/ATTEMPTS.md. Refresh the table with `python3 harness/scripts/sorry_table.py --write harness/STATUS.md`.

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
| A.I3.5 |  | exists_regularisation | CoulombCutoff/Infra/Potential/Holder.lean:39 | M | SKELETON | L0 | 0 |  |  |
| A.I3.3 |  | kernelConv_logLipschitz | CoulombCutoff/Infra/Potential/LogLipschitz.lean:25 |  | SKELETON | L0 | 0 |  |  |
| A.I6.2 |  | bernstein_row_conditional | CoulombCutoff/Infra/Probability/BernsteinRow.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I6.7 |  | khintchine_rademacher | CoulombCutoff/Infra/Probability/Khintchine.lean:21 | H | SKELETON | L0 | 0 |  |  |
|  |  | IsVPFlowOn.energy_identity | CoulombCutoff/Infra/VP/Apriori/Energy.lean:672 |  | SKELETON | L0 | 0 |  |  |
|  |  | IsVPFlowOn.kinetic_le | CoulombCutoff/Infra/VP/Apriori/Energy.lean:929 |  | SKELETON | L0 | 0 |  |  |
| A.I4.3 |  | vp_mass_eq_one | CoulombCutoff/Infra/VP/Bounds.lean:38 | H | SKELETON | L0 | 0 |  |  |
| A.I4.4 |  | velocity_decay | CoulombCutoff/Infra/VP/Bounds.lean:46 |  | SKELETON | L0 | 0 |  |  |
| A.I4.4 |  | velocity_exp_moment | CoulombCutoff/Infra/VP/Bounds.lean:56 |  | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | characteristic_hasFDerivAt | CoulombCutoff/Infra/VP/Bounds.lean:65 | M | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | characteristic_contDiff_two | CoulombCutoff/Infra/VP/Bounds.lean:76 | M | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | characteristic_inverse_holder | CoulombCutoff/Infra/VP/Bounds.lean:90 | M | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | vpSolution_contDiff_two | CoulombCutoff/Infra/VP/Bounds.lean:103 | M | SKELETON | L0 | 0 |  |  |
| A.I4.6 |  | norm_logGrad_le | CoulombCutoff/Infra/VP/Bounds.lean:111 | M | SKELETON | L0 | 0 |  |  |
| A.I4.7 |  | norm_selfField_C2_le | CoulombCutoff/Infra/VP/Bounds.lean:121 | M | SKELETON | L0 | 0 |  |  |
|  |  | vp_bounds | CoulombCutoff/Infra/VP/Bounds.lean:134 |  | SKELETON | L0 | 0 |  |  |
| A.I5.3 |  | vp_global_existence_forward | CoulombCutoff/Infra/VP/GlobalExistence.lean:20 | M | SKELETON | L0 | 0 |  |  |
| A.I5.2 |  | vp_local_existence | CoulombCutoff/Infra/VP/LocalExistence.lean:24 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | exists_vpSolution_of_isShortDatum | CoulombCutoff/Infra/VP/NonVacuity.lean:22 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | vp_solution_unique_on | CoulombCutoff/Infra/VP/SolutionOn.lean:77 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | exists_vpSolution_on_union | CoulombCutoff/Infra/VP/SolutionOn.lean:84 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | shortMainNonVacuity_holds | CoulombCutoff/MainTheorem.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.Set.13 |  | IsShortDatum.isLongDatum | CoulombCutoff/Setting/Data.lean:83 |  | SKELETON | L0 | 0 |  |  |
| A.S1.5 |  | closeEncounter_prob_formula | CoulombCutoff/Short/S1Intro/Dichotomy.lean:39 |  | SKELETON | L0 | 0 |  |  |
| A.S1.5 |  | q_r_asymp | CoulombCutoff/Short/S1Intro/Dichotomy.lean:50 |  | SKELETON | L0 | 0 |  |  |
| A.S1.4 |  | closeEncounterDichotomy | CoulombCutoff/Short/S1Intro/Dichotomy.lean:62 | M | SKELETON | L0 | 0 |  |  |
| A.S2.1 |  | vp_bounds_holds | CoulombCutoff/Short/S2Log/Bounds.lean:67 | M | SKELETON | L0 | 0 |  |  |
| A.S4.10 |  | active_bound | CoulombCutoff/Short/S4Average/Active.lean:37 | M | SKELETON | L0 | 0 |  |  |
| A.S4.23 |  | averaging_core | CoulombCutoff/Short/S4Average/Assembly.lean:80 | H | SKELETON | L0 | 0 |  |  |
| A.S4.23 |  | fixed_time_of_averaging | CoulombCutoff/Short/S4Average/Assembly.lean:101 | H | SKELETON | L0 | 0 |  |  |
| A.S4.21 |  | colouring_good | CoulombCutoff/Short/S4Average/Colouring.lean:42 | H | SKELETON | L0 | 0 |  |  |
| A.S4.21 |  | colourSum_expectation | CoulombCutoff/Short/S4Average/Colouring.lean:60 | H | SKELETON | L0 | 0 |  |  |
| A.S4.17 |  | common_label_expectation | CoulombCutoff/Short/S4Average/CommonLabel.lean:35 |  | SKELETON | L0 | 0 |  |  |
| A.S4.17 |  | common_label_bound | CoulombCutoff/Short/S4Average/CommonLabel.lean:46 |  | SKELETON | L0 | 0 |  |  |
| A.S4.12 |  | goodSet_exists | CoulombCutoff/Short/S4Average/Good.lean:45 | H | SKELETON | L0 | 0 |  |  |
| A.S4.20 |  | two_partner_tail | CoulombCutoff/Short/S4Average/LaplaceTail.lean:36 | H | SKELETON | L0 | 0 |  |  |
| A.S4.22 |  | last_sum_le | CoulombCutoff/Short/S4Average/Last.lean:42 |  | SKELETON | L0 | 0 |  |  |
|  |  | long_sum_high_centred | CoulombCutoff/Short/S4Average/LongSum.lean:310 |  | SKELETON | L0 | 0 |  |  |
|  |  | long_sum_high_omitted | CoulombCutoff/Short/S4Average/LongSum.lean:328 |  | SKELETON | L0 | 0 |  |  |
| A.S4.1 |  | centred_primitive | CoulombCutoff/Short/S4Average/Primitives.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.S4.19 |  | two_partner_second_moment | CoulombCutoff/Short/S4Average/TwoPartners.lean:32 | H | SKELETON | L0 | 0 |  |  |
| A.S4.18 |  | two_time_integral_le | CoulombCutoff/Short/S4Average/TwoTime.lean:29 | H | SKELETON | L0 | 0 |  |  |
|  |  | rowH_flow_lipschitz | CoulombCutoff/Short/S4Average/WeightDeriv.lean:139 |  | SKELETON | L0 | 0 |  |  |
| A.S4.14 |  | velocity_tail_exceptional | CoulombCutoff/Short/S4Average/WeightDeriv.lean:154 |  | SKELETON | L0 | 0 |  |  |
| A.S4.14 |  | weight_deriv_bound_on_good | CoulombCutoff/Short/S4Average/WeightDeriv.lean:173 |  | SKELETON | L0 | 0 |  |  |
| A.S5.9 |  | adjoint_solution_C2b | CoulombCutoff/Short/S5Consequences/Adjoint.lean:77 | H | SKELETON | L0 | 0 |  |  |
| A.S5.5 |  | encounter_prob_le | CoulombCutoff/Short/S5Consequences/Encounters.lean:64 | M | SKELETON | L0 | 0 |  |  |
| A.S5.10 |  | fluct_derivative_identity | CoulombCutoff/Short/S5Consequences/FluctIdentity.lean:50 | H | SKELETON | L0 | 0 |  |  |
| A.S5.11 |  | fluctCovMatrix_posSemidef | CoulombCutoff/Short/S5Consequences/Fluctuations.lean:64 | H | SKELETON | L0 | 0 |  |  |
| A.S5.11 |  | fluctuation_clt_holds | CoulombCutoff/Short/S5Consequences/Fluctuations.lean:89 | H | SKELETON | L0 | 0 |  |  |
| A.S5.3 |  | E_forceDefect_sq_le | CoulombCutoff/Short/S5Consequences/ForceDefect.lean:69 |  | SKELETON | L0 | 0 |  |  |
| A.S5.4 |  | sup_Z_sub_barZ_sq_le | CoulombCutoff/Short/S5Consequences/Gronwall.lean:36 | M | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | velocity_param_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:49 | H | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | neighbour_count_param_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:57 | H | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | neighbour_sum_param_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:68 | H | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | neighbour_sum_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:78 | H | SKELETON | L0 | 0 |  |  |
| A.S5.2 |  | trajectory_error_holds | CoulombCutoff/Short/S5Consequences/Trajectories.lean:82 | M | SKELETON | L0 | 0 |  |  |
| A.S5.7 |  | visit_contributes_to_H | CoulombCutoff/Short/S5Consequences/Traversal.lean:30 | H | SKELETON | L0 | 0 |  |  |

## Fable log

| # | Node | Trigger | Outcome |
|---|---|---|---|
