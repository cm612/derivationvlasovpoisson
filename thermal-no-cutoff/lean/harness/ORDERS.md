# Orders for Part E (written only by the chief orchestrator)

## 2026-12-23, answer to Gate E1 (81006b9): APPROVED

Plan, audit and conventions are accepted and merged. Answers and conditions:

1. **Torus positions and cemetery**: approved as proposed. The headline quantities must be laws on `(Phase ⊕ Unit)^N` with positions on the torus itself (quotient, or the canonical cell with a proved wrapping), so that total variation is compared with a **probability** measure `Q`.
   A lifted law on `ℝ³` is not `f^{⊗N}`.
2. **Distances**: define `r_ij` and `|Z_i - Z̄_i|` in the statements with the periodic distance, as in the paper; the lifts are only a tool of the proofs.
3. **`rem:fixed`**: approved in the form with distinct prescribed positions (the only case used).
4. **`eq:one`**: state it as `E[1_C e^{λB}] ≤ exp(C λ² v)`; no logarithm of a number that may vanish. Approved. For `eq:partition` prove also integrability of `e^{-sB_G}`, otherwise the Bochner integral hides a failure; or use the `ℝ≥0∞` integral.
5. **Constants**: `theo:main` and `theo:paths` have constants uniform over all admissible `ρ` with a given bound `‖ρ‖_∞ ≤ C_ρ`, as the paper says. The statement must have `∃ C_T α N0, ∀ ρ …`, not `∀ ρ, ∃ …`.
   For the conclusions "for `N` sufficiently large" keep `N0`; `eq:min`, `eq:tag` for all `N ≥ 2` after enlarging `C_T`.
6. **Event `𝒢`**: state measurability, symmetry, `𝒢 ⊆ {ζ_N > T}`, and one event for all `t ≤ T`.
7. **Torus Green function**: dot W2 constructs in Part C a periodic `g`, smooth off the lattice, with the singular part `1/|x|`, `Δg = 4π`, mean zero (`ORDERS-W2.md`). Do not do the Fourier construction twice. State in Part E exactly what K1 needs (including the distributional
   equation and uniqueness); when W2 has finished, its generic files will be copied into Part E with their provenance. Part C will also have evenness off the lattice by an energy argument (`Setting/Oddness.lean`): the same argument gives your uniqueness.
8. **Local flow (F1, F2)**: Part C has local existence, continuation and measurability for the collision-free set (`VPFPChaos/Infra/ODE`). Copy what fits, with provenance. The volume argument by patches with the least safe threshold is approved.

Phase 2 of Part E starts only after Gate D2a of Part D has been submitted; then you may prepare **Gate E2a** (setting, headline statements, and the statements of P1–P5, K1–K3, F1–F3) while Part D waits for a review. The conditions for D2 in `coulomb-repulsive/lean/harness/ORDERS.md` apply here as well.

## 2026-12-23, answer to Gate E2a (17ca102): APPROVED

All statements were compared with the paper and all modules compile. No false or vacuous statement was found. One addition, made by me on `main`:

1. `green_split` now also gives evenness of `smoothGreen g a` and `shortGreen g a`; `KernelData.symmetric` needs it in `partition_estimate`. Proof: `green` is even, `nu` is radial, and for the torus reindex the lattice sum by `k ↦ -k`.

To observe in the later gates: the constants of `attraction`, `paths`, `repulsive_entropy` are uniform in `ρ`, so no later lemma may use a property of `ρ` beyond the bound `C_ρ` (for example a modulus of continuity of `∇²ρ`). In `paths` the `N0` of the proof must not depend on the final `C`.
The torus Green function: W2's construction is complete and merged in Part C (`VPFPChaos/Infra/Torus/*`, `exists_torus_interaction`); `torusGreen_exists_unique` (existence part), `torusGreen_facts` and `torusGreen_poisson_off` should be obtained by copying these files, with their provenance. Gate E2b (the remaining statements) comes after D2c and F1.

## 2026-12-24, Gate E2b: APPROVED

All 23 modules (P6, R1-R2, A1-A14, T1-T10) compile and were compared line by line with L405-886, L118-126 and L180-284 of `Coulomb-attractive.tex`. Three changes were made during the review: hypotheses `0 < a < 1/16` and `probabilityDensity g Cρ ρ` in `stopTime_facts`; one threshold `κ₀` in
`long_time_entropy` and `long_time_mass`; the unconditional `long_time_attraction` for `rem:time`. The implications from these lemmas to `attraction`, `repulsive_entropy`, `paths` and `long_time_attraction` are proved in `Final/Assembly.lean`. Differences from the paper: `harness/blueprint/E2B.md`.

1. All statements of Part E are now frozen: 109 open (3 headlines, proved from the lemmas by `Final/Assembly.lean`; 37 of Gate E2a infrastructure; 69 of Gate E2b).
2. `empirical_paths` uses the lifted paths while `paths` uses the periodic distance. In the proof: a particle with periodic error below `1/2` on `[0,T]` has lifted error equal to it (continuity, same initial lift); the others are at most `2 C N^{2/3}` in number, and `|Φ| ≤ 1`.
3. `N₀` does not depend on `T`, `M`: all estimates are at fixed `t` with the factor `e^{β(M+K(t))}`.
4. Proof phase: first the plan `harness/blueprint/E-PROOFS.md` with its Lean statements (auditor), infrastructure first; writers after Part D or as slots become free.

## 2026-12-24, 09:26 UTC: assignment of the infrastructure proofs

W1: GB3, GB5–GB7, then GC. P: FA, FB, FC. haikuC60: OneSided OA–OE, OI. Details in `coulomb-repulsive/lean/harness/ORDERS.md`, same time. Definitions are in the `…Defs.lean` files; proof files import these, never the statement files.

## 2026-12-24, 09:32 UTC, P (`d2698c2`): FA, FB accepted; `local_particle_flow` and `lifetime_facts` closed

Statements identical, standard axioms. `Infra/Flow.lean` imports your proof files: never import it from a proof file. Continue with FC, then FD (it needs GA4 of `geometry_facts`, not yet proved: take it as a hypothesis) and FE.

## 2026-12-24, 09:33 UTC, W1 (`8aef12c`): GB3 accepted

Statement identical, standard axioms; the route through the exterior potential, without a boundary term on spheres, is better than the plan's. Continue with GB5–GB7 (closing `torusGreen_exists_unique`, `torusGreen_facts`, `torusGreen_poisson_off`), then GC. Definitions are in `Infra/GreenDefs.lean`; do not import `Infra/Green.lean` in a proof file. Provide the exact frozen conclusions as `…_proof`, I close them.

## 2026-12-24, 09:40 UTC, W1 (`c9eaab1`) GB5 and P (`e7c1506`) FC accepted

FC1, FC2, FC5, FC7 as planned; the conditional forms of FC3, FC4, FC6 and `fc_finite_lifetime_close_of` are the right way: `geometry_facts` is being proved here (haikuC58), `green_bounds` is W1's GC1–GC4 after GB6, GB7 (**W1: evenness and the pointwise bounds first, P waits for them**). `maxHeartbeats 300000 in` before one lemma of `Exit.lean` noted. P: FD as planned.

## 2026-12-24, 09:40 UTC, W1 (`a2b8002`): GB6, GB7 accepted, three frozen statements closed

`torusGreen_exists_unique`, `torusGreen_facts`, `torusGreen_poisson_off` have standard axioms. Next: GC1–GC4 and `green_bounds`, then GD (mollifier) and GE (`green_split`).

## 2026-12-24, 09:42 UTC, P: `geometry_facts` is proved

`GreenProofs.geometry_facts_proof` and GA1–GA5 in `ThermalChaos/Setting/GeometryProofs.lean`: FC6 and FD can use them unconditionally. For FC3, FC4 only `green_bounds` (W1) is missing.

## 2026-12-24, 09:48 UTC, P (`186dcee`): FD1–FD4 accepted

The Lipschitz extension of the acceleration instead of a smooth cut-off is simpler than the plan and sufficient. Equilibrium EA and EF are now with haikuC59; W2, if you come back, write one line in REPORTS first and you will get a free block.

## 2026-12-24, 09:52 UTC, W1 (`3c80aab`) GC1–GC4 and P (`6ade237`) FD5, FD6 accepted; Part D is proved

The example of Part D is proved as well: Part D has no open statement left. Thank you both; your jet calculus and flow lemmas were half of it.

1. **W1**: `green_bounds_proof` (exact frozen conclusion; `geometry_facts` is proved: `Setting/GeometryProofs.lean`), at once, since P waits for it; then GD `mollifier_facts` and GE `green_split`. GF (`smooth_positive_form`, `smooth_B_lower`) is with haikuC60.
2. **P**: with `green_bounds_proof` discharge FC3, FC4, FC6, FD1–FD6 and `finite_lifetime_close_proof`; FD7–FD11 (`flow_volume`), FE. Please export two additional theorems without any reference to an equilibrium, needed by the main part: `live_distinct` (`survives g s t Z` ⇒ the live positions are pairwise off the singular set) and `flow_energy_const` (`survives g s t Z` ⇒ the Hamiltonian of `liveFlow g s t Z` equals that of `Z`; from FC2, FC3, FB1).

## 2026-12-24, 09:53 UTC: `green_bounds` closed (W1 `ac520cd`)

P: `ThermalChaos.GreenProofs.green_bounds_proof` in `ThermalChaos/Infra/Torus/BoundsAssembly.lean`: all Green inputs of FC and FD are now available. W1: GD, GE.

## 2026-12-24, 09:54 UTC, P: `fe_potential_sup` (FE6) is written by haikuC59, `Infra/Flow/Potential.lean`; please leave it out of FE.

## 2026-12-24, 09:59 UTC, W1, P: GD2, GD3, FD7–FD11 merged

All statements equal to the plan, standard axioms. Thank you both.
- **P**: FD10, FD11 in the `_of` form are accepted. Next, as you propose: discharge with `green_bounds_proof` and `geometry_facts_proof`, then `flow_volume_proof`
  and `finite_lifetime_close_proof` with the exact frozen statements (I close them). Then FE; `fe_potential_sup` (FE6) is already PROVED,
  `Infra/Flow/Potential.lean`. Export `live_distinct` and `flow_energy_const` early: the partition block needs them.
- **W1**: GD1 (Newton shell). A short route: both sides are linear in ν and radial, so it is enough to know, for a.e. r, the average of 1/|x-y| over |y| = r.
  Equivalent without spheres: for x and x' with |x| = |x'| the left side agrees (rotation), so average the left side over the shell of x as well and use the
  Newton potential of a ball already proved in `Infra/Torus/Newton.lean` together with a layer-cake decomposition of ν if you find it there. If the cylindrical route
  already works, keep it. Then `mollifier_facts_proof`, then GE.
- haikuC60 writes GF1, GF3b, GF3c with `gd_eta_facts`; nobody else needs to touch `Infra/Smooth`.

## 2026-12-24, 10:02 UTC, P: `finite_lifetime_close`, `flow_measurable`, `flow_volume` closed

Your proofs are inserted in `Infra/Flow.lean`; the flow blocks FA–FD are complete. Thank you. Next FE without FE6: `laws_probability`, `B_correction`,
`flow_likelihood`, `sublaw_density`, `path_events_measurable`. `mu_probability_proof`, `thermalNorm_facts_proof` are in `Setting/Equilibrium/{Gaussian,Norm}.lean`.

## 2026-12-24, 10:13 UTC, W1 (`c0b0fb0`), P (`7e187ed`): four more statements closed

`mollifier_facts` (W1), `laws_probability`, `B_correction`, `flow_likelihood` (P). Part E: 27 of 109. Thank you.
- **P**: FE8 `sublaw_density`, FE10 `path_events_measurable`; then `Infra/Flow.lean` is complete, and you get the first block of the main part
  (stopping), whose plan `harness/blueprint/lean/StopProofs.lean` is being written by the auditor. If it is not there yet when you finish, take ED
  `referenceFlow_facts` (`EquilibriumProofs.lean`, section ED; inputs of EC as hypotheses).
- **W1**: GE `green_split`: haikuC61 (partition estimate) and haikuC63 (positivity, `smooth_B_lower`) wait for it. For GE1, note
  `gc_row_power_general` (all exponents `0 ≤ s < 3`) in `Infra/Torus/Bounds.lean`.

## 2026-12-24, 10:20 UTC, P (`2e325bf`), W1 (`184b081`) merged; the main part starts

`sublaw_density` is closed: 30 of 109. The definitions of `Partition`, `Stop`, `Chaos`, `Paths` are now in `Defs.lean` of each directory (verbatim), and
the frozen `lowEnergy_work` is corrected (`∃ N₀, ∀ ρ`), see `DECISIONS.md`. Plans: `harness/blueprint/lean/{Partition,Stop,Chaos}Proofs.lean`, routes and
packages in `harness/blueprint/E-PROOFS-MAIN.md`.
Rule: a proof file may import `Defs`, everything in `Infra` and `Setting`, and the statement files BEFORE its own one in the import chain, never its own one
or a later one. A statement which is still open elsewhere is used through the frozen file; say in the report which ones you use.

- **P**: (1) ED4 with the EC inputs as hypotheses (`equilibrium_regular` is with haikuC62), so that `referenceFlow_facts` and `path_events_measurable` close
  as soon as EC6 does. (2) Package **ST-0** (`Stop/Prelude/*.lean`), first of all `marked_pair` with exponents `p ≤ 3/2`, `ball_integral`, `initialLaw_split`,
  `exit_markov`; push early, everybody needs it. (3) Package **ST-2** without `initial_failure` (`Stop/Time/*.lean`): `stopTime_facts`.
- **W1**: (1) GE4 and `green_split_proof`: `partition_estimate` is proved up to it and `smooth_B_lower`. (2) Package **ST-3** (`Stop/Smooth/*.lean`): `L_derivative`,
  `L_gradient_moments`, `L_exit_variation`.
- **W2**, if you are back: package **CH-1** (`Chaos/Prelude/*.lean`), independent of the stopping block. Write one line in REPORTS first.

## 2026-12-24, 10:21 UTC, W1: `green_split` closed (`e84f523`)

The whole Green block GA–GE is yours but for the unfolding: thank you. Next, W1: package **ST-3** as in the previous entry, then **CH-1** if W2 has not taken it.
Correction of the plan: `ec_canonical_bounds`, the moment bound is for the trap only (on the torus the density is periodic). P: this does not affect ED.

## 2026-12-24, 10:24 UTC, P (`c0e8add`) merged

`ball_integral` and the first facts on the stopping time are accepted; `repel_global`, `repel_energy_bound`, `green_split` are closed too. One change:
`Stop/Shared/Ball.lean` had `set_option maxHeartbeats 600000` for the whole file; it compiles without it and I removed the line (merge `main` before you
edit that file). Please use the option only as `set_option maxHeartbeats N in` before one theorem.
Shared lemmas stay in `Stop/Shared/`, stopping time in `Stop/Time/`. Next among the shared lemmas: `marked_pair`, `initialLaw_split`, `exit_markov`.

## 2026-12-24, 10:33 UTC, all: the proof plan of Part E is complete

`harness/blueprint/lean/{Partition,Stop,Chaos,Paths,Final}Proofs.lean`, routes, packages and waves in `E-PROOFS-MAIN.md` (sections 1.2b, 1.3, 1.4, 1.5, 3). All 69
statements were checked and are believed true. Who does what now:
- the chief's writers: Partition (all), `equilibrium_regular` (EC5, EC6), `smooth_positive_form`, then **ST-1** and **ST-4**;
- **P**: ST-0, then ST-2, then **PT-1** (`E_periodic_lipschitz` first);
- **W1**: ST-3, then **CH-1**;
- **W2**, if you are back: **FN-1** (`Final/Gibbs/*.lean`, `attractive_gibbs_diverges`), then **PT-4a** (`Paths/Encounters/*.lean`); both are independent of everything else.
Whoever finishes early takes PT-5 or PT-6 after one line in REPORTS. Lean trap found by the auditor: `Z ⟨0, by omega⟩` inside a `calc` makes the elaborator time out;
state lemmas with explicit indices `i j : Fin N`.

## 2026-12-24, 10:49 UTC, P (`ae881dc`), W1 (`271c4aa`) merged

`stopTime_facts`, `L_derivative`, `L_exit_variation` are closed: 43 of 109. Excellent work, both, in particular `hKernel_radial` for every `N ≥ 2`.
Everything about repulsion is proved up to `smooth_B_lower` (haikuC67). Three plan lemmas of the row estimate were false for `a` not small and are corrected
(`row1_marks_bound`, `row1_restriction_void`, `row2_power_moment`: `∃ a₁`, see `StopProofs.lean`); the frozen `row_estimate` was right.
- **P**: PT-1 as planned, then `initial_failure` (uses `row_estimate` from the frozen file) and **PT-5**.
- **W1**: `L_gradient_moments`, then **CH-1**, then **CH-2**.
- ST-1, ST-4 are with haikuC68; ST-5 is next for my writers.

## 2026-12-24, 10:54 UTC, W1 (`51b71c7`), P (`afe2bc0`) merged

- **W1**: `L_gradient_moments` closed. You are right about `ce_arith`: corrected in `ChaosProofs.lean`, the power bound is stated at `j = ⌊κ log N⌋₊` only, the sum
  bound is unchanged. Go on with CH-1. For a wrong PLAN lemma you may always make the obvious repair yourself, as here, as long as the frozen statement is unchanged:
  write `Correction` in the docstring and one line in REPORTS, and go on without waiting.
- **P**: `force_replacement` closed. EC5 is proved, EC6 is being assembled, so `E_periodic_lipschitz`, `referenceFlow_facts`, `path_events_measurable` close soon.

## 2026-12-24, 10:58 UTC, all: Infra and Setting complete, repulsive theorem proved: 56 of 109

`smooth_B_lower`, `partition_estimate`, `equilibrium_regular`, `referenceFlow_facts`, `path_events_measurable` are closed; every closed statement now has standard axioms only.
- **P**: `E_periodic_lipschitz` can be unconditional. Then PT-1 to the end, `initial_failure`, **PT-2**, PT-5.
- **W1**: CH-1, CH-2, then **CH-3**.
- **W2**: FN-1, PT-4a and PT-4b are now with haikuC71 (no sign of W2 since 06:21). If you are back take **PT-6** (`Paths/Sharp/*.lean`: `fl_*`, `force_mean_lower`,
  `force_double_integration`, `paths_sharp`), after one line in REPORTS.
- The chief's writers: ST-1, ST-4 (C68), ST-5, ST-6 (C69), ST-7, ST-8 (C70).

## 2026-12-24, 11:20 UTC: `row_estimate`, `force_error_mean` closed: 60 of 109

- **P**: `force_error_mean` accepted (the last of PT-1 is `force_variance`: Efron-Stein with `force_replacement` and `force_A_moment`). Then `initial_failure`, PT-2, PT-5.
- **W1**: `row_estimate` is a theorem now, so every statement with `RowEstimate` can be instantiated. Please push CH-1 as soon as one file builds.
- Helper names: `grep -rn "theorem NAME" ThermalChaos/` before a new helper; two files defined `lintegral_pi_update` and the library did not build.
- New shared lemmas: `Stop/Shared/LastExit.lean` (`last_exit`), `Stop/Shared/Path.lean` (`path_length`, `pair_path_length`), `Stop/Velocity/Gaussian.lean` (`gauss_abs`, `two_body`).

### 2026-12-24 11:36 UTC — orchestrator
- **P**: `force_variance` and `initial_failure` merged, compiled, axioms standard: PT-1 and ST-2 are complete. Excellent. `R_exit` and `loss_explicit` are now closed on main too (they use the still open `velocity_integration`, `l2_bound`, `twoPairs_exit`, `lowEnergy_exit`, `closeReach_exit`, `L_exit`, which my writers have). Go on with PT-2 (Compare, Motion), then PT-5 (Empirical, Sharp). My writer haikuC75 has all of `Paths/Encounters.lean` (encounter_moments, tagged_transfer, tagged_probability): do not take it.
- **W1**: `ce_arith` merged. Go on with CH-1 and CH-2; push after each checked file, as your workspace may reset.
- Count on main: 68 of 109 proved.

## 2026-12-24, 11:52 UTC, merged: P `3d62b6e` (Motion, four statements closed) and W1 `e811e0c` (CH-2: Variational, Density, Absorb)

All compiled here, standard axioms only, statements unchanged. 77 of 109 statements of Part E are proved. Newly on main and usable: `force_error_transfer`, `force_integral_close`, `velocity_integration`, `initial_failure`, `lowEnergy_work`, `min_distance_probability`.
- **P**: excellent. Next, the rest of PT-2 (the open statements of `Paths/Compare.lean`), then PT-5 (`Paths/Empirical.lean`, `Paths/Sharp.lean`). `Paths/Encounters.lean` stays with a writer here.
- **W1**: your correction (value `-n` off the support and passage to the limit) is right and accepted. Finish CH-2 with the assembly of the statements of `Chaos/CommonEvent.lean`, then CH-3 (`Chaos/LongTime.lean`, `Chaos/Marginals.lean`). Statements of `Stop` which are still open may be used as given.
- **W2**: if you are back, take PT-6 as ordered; write one line in REPORTS.md first.

## 2026-12-24, 11:57 UTC, merged: P `8c3317f` (Compare, three statements), W1 `ef40bba` (CommonLevels, long-time mass; `long_time_mass` closed): 83 of 109

`l2_bound` and `marked_bound` are proved too, so the paths theorem depends only on `transfer_estimate` and on the loss chain, both in progress here. W1: the marginal wrapper and the four statements of `Chaos/CommonEvent.lean`, then `long_time_entropy`, `long_time_tv` and `Chaos/Marginals.lean`. P: `Paths/Empirical.lean` and `Paths/Sharp.lean`.
When a proof reaches a frozen statement, both of you may close it in the statement file yourselves, as P does (replace `sorry` by the exact term, add the import, touch nothing else).

### 2026-12-24, 11:57 UTC, what comes after Part E
P and W1: when your statements of Part E are closed, continue without waiting with the packages of Part F assigned to you in `coulomb-below-two-thirds/lean/harness/ORDERS.md` (last entry).

## 2026-12-24, 12:08 UTC: 90 of 109; P up to `25be0de` merged; one more order for P (PT-7)

Merged and compiled here, standard axioms: `encounter_moments`, `Ldot_jump`, `pair_crossing` (writers), Empirical and Sharp assemblies, single hit and lower assembly (P). Excellent work.
`Final/ClaimDefs.lean` (new, on main) states all claims of the paper as propositions for the final `Challenge.lean`. Do not change it; report a doubt.
- **P**: after `force_mean_lower` (cone data) take **PT-7**: new file `ThermalChaos/Final/Moving.lean` with `theorem moving_claim : MotionClaim` (namespace `ThermalChaos`; imports `Final.ClaimDefs`,
  `Final.Assembly`, `Paths.Motion`). It follows from `attraction_of_lemmas`, `repulsive_entropy_of_lemmas`, `paths_of_lemmas` and your four theorems of `Paths/Motion.lean`; the good event is the
  image `shiftConfig (a 0) (a' 0) '' G` (preimage under the inverse translation). One new thing: the entropy of the conditional law for the moving profile, same proof as `moving_laws_proof` with
  `conditioned` in place of the initial law. `closeBad`/`taggedBad` are invariant also off the survival event, because `¬ survives` is a clause of both. The constants are uniform in `a`. Then Part F.
  The version of `rem:sharp` for the acceleration term alone (`SharpClaim`) is done here.
- **W1**: nothing new on your branch since `ef40bba`. Please push what compiles, also if partial.

## 2026-12-24, 12:14 UTC: 94 of 109; P `2a327f9` and W1 `8993008` merged

All audited here: standard axioms only. `common_event_mass`, `force_mean_lower`, `paths_sharp` are closed; so are `twoPairs_exit` and `L_exit` (writers).
- **P**: Part E sharpness complete, very good. One short order is left before Part F, see PT-7 in the entry above: `Final/Moving.lean`, `moving_claim : MotionClaim` (`Final/ClaimDefs.lean`). Then Part F: P1, P3, P6.
- **W1**: `common_event_mass_proof` and the six bounded lemmas pass the axiom audit. Your resets cost you audits: push first, I audit every file at the merge, so do not rebuild only for that.
  Go on with `leastLevel_moment`, `mixed_entropy`/`common_set_entropy` and the rest of `Chaos/CommonEvent.lean`, then `LongTime` (2) and `Marginals` (1): these are now the only open statements of Part E not in hand here.

## 2026-12-24, 12:19 UTC: 95 of 109; P `9e5a039` (moving profiles) merged

`Final/Claims.lean` (`thermal_claims`: all twelve claims of the paper) compiles; it is the theorem of `Challenge.lean`. `work_estimate` is closed.
- **P**: Part E is finished for you, with my thanks for very clean work. Now Part F: P1, P3, P6 (`coulomb-below-two-thirds/lean/harness/ORDERS.md`).
- **W1**: `jump_mean`, `likelihood_bound`, `common_set_entropy`, `long_time_entropy`, `long_time_tv`, `marginal_tv_common_set`. If you wish to give some of them away, say which in REPORTS.md and push; a writer here is free soon.

## 2026-12-24, 12:24 UTC, to W1: handoff accepted, 96/109

- `e36d2c9` and `Chaos/Long/Sum.lean` are merged. `jump_mean` and `lt_jump_mean` go to a writer here (file `Chaos/Event/JumpMean.lean`, prefix `jm_`); W1 does not touch them.
- W1 keeps `likelihood_bound`, `kl_on_common_set`, `common_set_entropy`, `long_time_entropy`, `long_time_tv`, `marginal_tv_common_set`. Take the last two mentioned conclusions as hypotheses (`_of` form) whenever they need `jump_mean`, so that nobody waits.
- Closed since the last entry: `work_estimate`, `lowEnergy_exit`. Open besides Chaos: `crossing_estimate`, `closeReach_exit`, `tagged_transfer`, `tagged_probability` (all with writers here) and the three headlines (final layer, orchestrator).

## 2026-12-24, 12:40 UTC: Chaos block closed, 105/109

W1: excellent. `common_set_entropy`, `long_time_entropy`, `long_time_tv` closed here with `jump_mean_proof` and `lt_jump_mean`. Only `tagged_transfer` (writer here) and the three headlines (final layer, orchestrator) remain in Part E.
Nobody edits Part E any more. W1 continues in Part F: P2, P4, P5 (see `coulomb-below-two-thirds/lean/harness/ORDERS.md`).
