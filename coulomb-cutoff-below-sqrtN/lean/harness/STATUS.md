# Status

Phase: 3 (proving). Phase 2 done 2026-12-16: skeleton of Stage A (setting, infrastructure I1–I6, rev4 §1–§5, statement layer, Challenge draft) compiles with open sorries; audited (5 auditor calls) and reviewed (lean-expert REVIEW); findings F1–F32 resolved (harness/REVIEW_FINDINGS.md); statements FROZEN (H5). Stage B (rev3) skeleton not started.
Counts: 11 open sorry declarations, 1511 proved, 161 files
Per-node attempt history: harness/ATTEMPTS.md. Refresh the table with `python3 harness/scripts/sorry_table.py --write harness/STATUS.md`.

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
| A.I6.2 |  | bernstein_row_conditional | CoulombCutoff/Infra/Probability/BernsteinRow.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I6.7 |  | khintchine_rademacher | CoulombCutoff/Infra/Probability/Khintchine.lean:21 | H | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | vp_solution_unique_on | CoulombCutoff/Infra/VP/SolutionOn.lean:97 | M | SKELETON | L0 | 0 |  |  |
| A.S5.9 |  | adjointSource_C2b | CoulombCutoff/Short/S5Consequences/Adjoint.lean:234 | H | SKELETON | L0 | 0 |  |  |
| A.S5.9 |  | adjointMild_volterra | CoulombCutoff/Short/S5Consequences/Adjoint.lean:460 | H | SKELETON | L0 | 0 |  |  |
| A.S5.9 |  | adjointMild_fixedPoint | CoulombCutoff/Short/S5Consequences/Adjoint.lean:483 | H | SKELETON | L0 | 0 |  |  |
| A.S5.9 |  | adjointMild_isAdjointSolution | CoulombCutoff/Short/S5Consequences/Adjoint.lean:503 | H | SKELETON | L0 | 0 |  |  |
| A.S5.10 |  | hasDerivAt_integral_adjoint | CoulombCutoff/Short/S5Consequences/FluctIdentity.lean:441 | H | SKELETON | L0 | 0 |  |  |
| A.S5.10 |  | adjointSource_sub_cutoff_le | CoulombCutoff/Short/S5Consequences/FluctIdentity.lean:652 | H | SKELETON | L0 | 0 |  |  |
| A.S5.10 |  | fluctDeriv_add_Rcal_le | CoulombCutoff/Short/S5Consequences/FluctIdentity.lean:669 | H | SKELETON | L0 | 0 |  |  |

## Fable log

| # | Node | Trigger | Outcome |
|---|---|---|---|
