# Status

Phase: 3 (proving). Phase 2 done 2026-12-16: skeleton of Stage A (setting, infrastructure I1–I6, rev4 §1–§5, statement layer, Challenge draft) compiles with open sorries; audited (5 auditor calls) and reviewed (lean-expert REVIEW); findings F1–F32 resolved (harness/REVIEW_FINDINGS.md); statements FROZEN (H5). Stage B (rev3) skeleton not started.
Counts: 15 open sorry declarations, 1260 proved, 149 files
Per-node attempt history: harness/ATTEMPTS.md. Refresh the table with `python3 harness/scripts/sorry_table.py --write harness/STATUS.md`.

Resume notes (2026-12-17, session 2, later checkpoint):
- Merge policy (user, this session): after each verified batch push the branch and `HEAD:main` (plain push).
- Closed since the last checkpoint: eq:bounds chain complete (`vp_bounds` standard axioms: FlowTools, FieldTools, LogLipschitz, A.I3.5 Regularisation); non-vacuity assembly and explicit datum (DatumExample); §5 Neighbours, Encounters, Trajectories; §4 TwoTime, CommonLabel, TwoPartners/LaplaceTail (modulo g-centring), Last; S1 dichotomy (modulo q_r_asymp); averaging_core and fixed_time_of_averaging (modulo the clause nodes A.S4.23a-c).
- Open main-chain nodes (Theorem 1): A.S4.21 colouring (agent), A.S4.19 sub-node `gP_integral_snd_eq_zero` (agent), WeightDeriv `rowH_flow_*` (agent), A.S4.23a `Qfixed_poly_bound`, A.S4.23b `Pfixed_flow_identity`, A.S4.23c `fixed_bad_set`.
- Other open: existence chain A.I5.2/3/5 (non-vacuity only), A.S1.5 q_r_asymp, §5 A.S5.9-11 (fluctuations), deferred/unused A.I1.6, A.I6.2, A.I6.7.
- Downstream olean staleness is invisible to the mtime check: after an upstream proof lands, run `harness/scripts/regen.py <Module>` before trusting `#print axioms` downstream.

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
| A.I6.2 |  | bernstein_row_conditional | CoulombCutoff/Infra/Probability/BernsteinRow.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I6.7 |  | khintchine_rademacher | CoulombCutoff/Infra/Probability/Khintchine.lean:21 | H | SKELETON | L0 | 0 |  |  |
| A.I5.3 |  | vp_global_existence_forward | CoulombCutoff/Infra/VP/GlobalExistence.lean:20 | M | SKELETON | L0 | 0 |  |  |
| A.I5.2 |  | vp_local_existence | CoulombCutoff/Infra/VP/LocalExistence.lean:24 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | vp_solution_unique_on | CoulombCutoff/Infra/VP/SolutionOn.lean:97 | M | SKELETON | L0 | 0 |  |  |
| A.S1.5 |  | q_r_asymp | CoulombCutoff/Short/S1Intro/Dichotomy.lean:94 |  | SKELETON | L0 | 0 |  |  |
| A.S4.23c |  | fixed_bad_set | CoulombCutoff/Short/S4Average/AssemblyBad.lean:29 |  | SKELETON | L0 | 0 |  |  |
| A.S4.23b |  | Pfixed_flow_identity | CoulombCutoff/Short/S4Average/AssemblyFlow.lean:28 |  | SKELETON | L0 | 0 |  |  |
| A.S4.23a |  | Qfixed_poly_bound | CoulombCutoff/Short/S4Average/AssemblyPoly.lean:23 |  | SKELETON | L0 | 0 |  |  |
| A.S4.19 |  | gP_integral_snd_eq_zero | CoulombCutoff/Short/S4Average/TwoPartnersAux.lean:46 | H | SKELETON | L0 | 0 |  |  |
|  |  | rowH_flow_deriv_bound | CoulombCutoff/Short/S4Average/WeightDeriv.lean:672 |  | SKELETON | L0 | 0 |  |  |
| A.S5.9 |  | adjoint_solution_C2b | CoulombCutoff/Short/S5Consequences/Adjoint.lean:77 | H | SKELETON | L0 | 0 |  |  |
| A.S5.10 |  | fluct_derivative_identity | CoulombCutoff/Short/S5Consequences/FluctIdentity.lean:50 | H | SKELETON | L0 | 0 |  |  |
| A.S5.11 |  | fluctuation_clt_holds | CoulombCutoff/Short/S5Consequences/Fluctuations.lean:115 | H | SKELETON | L0 | 0 |  |  |

## Fable log

| # | Node | Trigger | Outcome |
|---|---|---|---|
