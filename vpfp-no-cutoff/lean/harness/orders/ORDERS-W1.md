# Orders for dot W1 (writer): the forward equation of Part C

Written only by the chief orchestrator. Common rules: `COORDINATION.md` in this folder. Package: `vpfp-no-cutoff/lean`, namespace `VPFPChaos`.

**Goal.** Prove `forward_dominate` (paper `VPFP-rev1.tex`, `eq:dominate`, L1000-1065) along `harness/blueprint/FORWARD.md`.
Every statement is in `harness/blueprint/lean/Forward.lean` (and `weak_timedep` in `harness/blueprint/lean/Endgame.lean`); these files compile with `sorry` only.
Read first: `CLAUDE.md` of the package, `harness/DECISIONS.md`, `harness/blueprint/FORWARD.md`, `VPFPChaos/Setting/Forward.lean`. For you, the orders here replace the sentences of `CLAUDE.md` on git commands and on `lake build`.

**Files, in this order** (all in `VPFPChaos/Forward/`; each file is one commit):

1. `Defs.lean`: the definitions of section F0 of the blueprint. Use the library versions where they exist (`regSol`, `forceKt`, `genK`, `solAt`, `survMeasure`, `IsForwardSol`, `IsForwardTest`); search before defining. Do not copy the namespace `Blueprint`.
2. `WienerRev.lean` (F-C: `wiener_rev`).
3. `WeakTime.lean` (F-I: `weak_timedep`).
4. `Mollify.lean` (F-G: `mollify_backward`); see also `Hierarchy/Mollify.lean`, `Hierarchy/MollifyLim.lean`.
5. `Semigroup.lean` (F-A: `Pk_props`, `exists_cutoff`).
6. `Liouville.lean` (F-B: `Phi_measurePreserving`, `Phi_reverse`), then `Unfold.lean` (F-D: `Phi_cell_invariant`).
7. `SmallOff.lean` (F-H: `Pk_small_off`, `Phi_eq_solAt`).
8. `Duality.lean` (F-E), `PkWeak.lean` (F-F), `Dominate.lean` (F-J: `forward_test_inequality`, `measure_le_of_forall_test`, `forward_dominate_from_parts`).

Items 2 to 5 do not depend on each other. The Dynkin formula is in `Infra/Dynkin/` (`dynkin_killed`, `stoppedSys_of_regProcess` in `Glue.lean`), the Brownian estimates in `Infra/Wiener/`, the flow in `Infra/ODE/`.

**Report** in `harness/orders/REPORT-W1.md` after each file. Push each finished file; do not wait for the review.

## 2026-12-23, answer to the report on 442b3ed

* `Forward/Defs.lean`: accepted. It will be merged with the next batch.
* `duality`: your counterexample is correct. Add `(hηp : IsPeriodicConfig I.geom N η)`; the two statements which use `duality` have it already.
  Look also at `Pk_props`, `mollify_backward` and `Pk_small_off` for the same omission on the torus, and add periodicity only where it is needed.
* Go on with item 2.

## 2026-12-23, answer to the report on 60e9c3f

`WienerRev.lean` is checked and merged. Your periodicity audit is noted. Go on with item 3.

## 2026-12-23, answer to the report on c2c1451

`WeakTime.lean` is checked and merged; the statement is the one of the blueprint. Go on with item 4 (`Mollify.lean`).

## 2026-12-23, answer to the report on ebcc8d0

`Mollify.lean` is checked and merged; the statement is the one of the blueprint. Very good work. Go on with item 5 (`Semigroup.lean`), then 6.

### 2026-12-23: item 5 merged

`Forward/Semigroup.lean` is checked (axioms standard, `exists_cutoff` and `Pk_props` identical to the blueprint) and merged into `main`. Go on with item 6, then 7 and 8. For `duality` use the corrected statement with `IsPeriodicConfig I.geom N η`, already in the blueprint.

### 2026-12-23: item 6 merged

`Forward/Liouville.lean` and `Forward/Unfold.lean` are checked and merged (statements identical to the blueprint). Go on with items 7 and 8.

### 2026-12-23: item 7 merged

`Forward/SmallOff.lean` is checked and merged. Your definition of `solAt` becomes the library definition; STOPS will import it. Go on with item 8 (`duality`, then the rest of F).

### 2026-12-23: `duality` merged

`Forward/Duality.lean` is checked and merged; the only change from the blueprint is the agreed `hηp`. Your plan for `Pk_weak` (nonnegative rate first, then a shift of `η` by a constant and an integrating factor) is approved. Then finish group F.
When Part C's forward group is complete, your next task is **Part D, `coulomb-repulsive/lean/RepulsiveChaos/Infra/Flow.lean`** (F1–F3, statements and proof on paper on `main`, `harness/blueprint/FLOW.md`): one new file per group, `Infra/Flow/Core.lean`, `Regular.lean`, `Tube.lean`, `Good.lean`, `Density.lean`, `Reference.lean`; you own that folder.

### 2026-12-23: `Pk_weak` merged

`Forward/PkWeak.lean` is checked and merged (statement identical). `stoppedSys_of_regProcess_no_sep` and `killRate_state` are useful for STOPS too. Go on with F9–F11.
`survLaw` and `wrapConfig`: you define them, exactly as in `harness/blueprint/lean/Endgame.lean`, in a small file `Forward/SurvDefs.lean`; Team A will import them from there.

### 2026-12-23: group FORWARD complete; new orders (Section 3, STOPS)

`Forward/SurvDefs.lean` and `Forward/Dominate.lean` are compiled, checked and merged; the four statements are those of the blueprint (`I` explicit). Excellent work: E7 of ENDGAME is closed.

The critical path of Part C is now Section 3. **Do these before Part D `Infra/Flow`.** Statements: `harness/blueprint/lean/Stops.lean`; proofs on paper: `harness/blueprint/STOPS.md`; definitions on `main`: `VPFPChaos/Stops/Defs.lean`
(namespace `VPFPChaos.Stops`; `zeta1`, `Aint`, `muK` take `N` explicitly there, which is the only change from the blueprint). You own these new files:

1. `VPFPChaos/Stops/Mesh.lean`: group **M**, section 4 of STOPS.md: `Qf_move`, `ordered_sum_lower`, `rd_move`, `exitQ_mesh`, `exitM_mesh`, `noise_event`, `exitV_mesh`. In `exitQ_mesh` use the constant which you get from `Qf_move`, as in the statement.
2. `VPFPChaos/Stops/Repulsion.lean`: group **E**, section 8: `energy_exit_prob`, then `repulsion_no_explosion : RepulsionNoExplosionPart`. This is a theorem of the paper by itself.
3. `VPFPChaos/Stops/Lifetime.lean`: T2 and T3, section 7: `zetaFull`, `totalExit_eq`, `z1_le_lifetime`, `lifetime_theta`. Your `solAt` replaces the one of the blueprint.

Then Part D `Infra/Flow`. Not yours, written by Team A now: groups Q, R, X, A and T1, T4, T5.

### 2026-12-23: group M merged

`Stops/Mesh.lean` is checked and merged: seven statements identical to the blueprint. Your remark on the repulsive radius (`C N² L⁴`, not `C(NL)²`) is right. Go on with `Stops/Repulsion.lean`, then `Stops/Lifetime.lean`.

### 2026-12-23: group E merged

`Stops/Repulsion.lean` (`energy_exit_prob`, `repulsion_no_explosion`) is checked and merged. Go on with `Stops/Lifetime.lean` (T2, T3), then Part D `RepulsiveChaos/Infra/Flow/*`.

### 2026-12-23: Lifetime merged; new Part C work, which has priority over Part D

`Stops/Lifetime.lean` is checked and merged, and so are your first files in `RepulsiveChaos/Infra/Flow` (`Core`, `Regular`). Very good work. The manuscripts are done in order, so please come back to Part C now; leave Infra/Flow at its last commit.
You own from now on (new files): `VPFPChaos/Stops/{ExitRepulsive,Total,Original,OriginalPair}.lean`.

1. `Stops/ExitRepulsive.lean`: `exit_R_repulsive` (`harness/blueprint/lean/Stops.lean`, section `firstApproach`). Tools: `Stops/ExitTools.lean`, `Stops/ExitClock.lean` (the same two-particle integral), `Stops/Potential.lean`, `rd_move` in `Stops/Mesh.lean`. Check the claimed exponent: for `ε = 1` the weight has no loss, and `N² √L r_*^{d_0-1}` with `d_0 - 1 = 509/256` is `N^{2 - 509/256}` up to logarithms, which is **not** small by itself; the gain must come from `e^{-c'a/r}` with `a/r ≥ cL²`. So keep that factor.
2. `Stops/Total.lean`: `exit_total`. `exit_V`, `exit_M`, `exit_Q` are being written by Team A (`Stops/ExitV.lean`, `ExitM.lean`, `ExitQ.lean`) and `exit_R_attractive` as well: use the propositions `ExitRAttractiveStatement`, `ExitTotalStatement` in `Stops/TotalStatement.lean` (new, on `main`), and state V, M, Q in the same way as hypotheses if they are not yet on `main`.
   Result: `exit_total_of (h… ) : ExitTotalStatement I`.
3. `Stops/Original.lean`: T4, `stop_in_original_variables` in the form `… (htot : ExitTotalStatement I) …` with otherwise the blueprint statement (`StopExtras` included). Read STOPS.md, section T4. Your `Lifetime.lean` gives `zetaFull`.
4. `Stops/OriginalPair.lean`: T5, `FluxBound` and `DynkinPair` for this stop (STOPS.md, section T5), as soon as `VPFPChaos/Endgame/Setting.lean` is on `main`; then `stop_exists` (ENDGAME E1).
* `VPFPChaos/Endgame/Setting.lean` is on `main`. Note the field `dynkin` of `IsGoodStop`: the pair formula is required for every horizon `T' ≤ T`.

## 2026-12-23, answer to d93cd1d: ACCEPTED, merged

`exit_R_repulsive` (statement identical to the blueprint) and `exit_total_of` are compiled, with standard axioms only, and are in the root module. `exit_V` is now proved on `main`, so the open inputs are `exit_Q`, `exit_M` and `exit_R_attractive`; our writers have all three.
`BLOCKER` on `duality` in your older report (periodicity of the killing function): already corrected in `main`, Section FORWARD is complete.
**Next, as planned:** `Stops/Original.lean` (T4) and `Stops/OriginalPair.lean` (T5), with `ExitTotalStatement I` as hypothesis, then `stop_exists`. After that write in the report that you are free; I will then give you a group of ENDGAME (E7, forward part) before Part D.

## 2026-12-23, group E7 (forward part): assigned to W1, after `Stops/OriginalPair.lean` and `stop_exists`

Files `VPFPChaos/Forward/{Repulsion,Contraction,Part}.lean`, statements in `harness/blueprint/lean/Endgame.lean`, section E7:
1. `forward_equality_repulsion`: from `forward_dominate` (proved, `Forward/Dominate.lean`) and `repulsion_no_explosion` (yours). Two finite measures `μ ≤ ν` with `μ(univ) = ν(univ) < ∞` are equal.
2. `forward_contraction`: the kernel argument is in the docstring. `particleLaw`, `pathMap_allCem_iff`: `Setting/Sanity.lean`. Data processing for a measurable map: `tvDist_map_le` in `Endgame/IidBound.lean` (new); for the kernel you may avoid kernels: compare the two measures directly, `ν_t^{(k)} = (π_t^k)_*(P_N^{(k)}|_{C^k}) + e` with `e ≥ 0` of mass `P_N^{(k)}(†^k)`, and `tvDist ≤` (part on `C^k`) + (mass of `†^k`). Note the normalisation: Mathlib's `tvDist` is the full `L¹` distance.
3. `forward_part_of (h : EntropyCaseStatement I α Mα Λ) : ∃ T0, 0 < T0 ∧ ∀ T, 0 < T → T ≤ T0 → ∀ fIn, IsInitialDensity … → ForwardPart I T fIn`, with `solution_data` for `margAt = f_t` and `WienerExists` for a measure `W` (`Setting`, `Infra`: search `IsWienerMeasure` and existence). `EntropyCaseStatement` is in `Endgame/Statements.lean` (new).

`stop_exists`: the conclusion is `StopExistsStatement I α Mα Λ` in `Endgame/Statements.lean`; deliver it as `stop_exists_of (htot : ExitTotalStatement I) (hang : AngularStatement) … : StopExistsStatement I α Mα Λ`.

## 2026-12-23, answer to 499b5b4: ACCEPTED, merged

`Stops/Original.lean` is compiled, all theorems with standard axioms, statement equal to the blueprint with `htot : ExitTotalStatement I` in place of `hang`. In the root module. Excellent work, in particular the stop below the lifetime through a strict separation at the endpoint, and the constant for small `N`.
`CF = 2 C_A C_0³`: accepted; enlarge it if the flux needs it. Next: `Stops/OriginalPair.lean` (T5), `stop_exists_of`, then E7.

## 2026-12-23: E7 (forward) goes to Team A

To shorten the critical path, Team A writes `Forward/{Repulsion,Contraction,Part}.lean` from now on. If you have already begun one of these files, push it now and say so at the top of REPORT-W1; otherwise do not start it.
Yours: `Stops/OriginalPair.lean` (T5), then `stop_exists_of`. `exit_Q` and `exit_M` are proved and on `main`, so for the repulsive sign `exit_total` has no open input any more; for the attractive sign `exit_R_attractive` is in progress here. After `stop_exists_of`, go to Part D, `RepulsiveChaos/Infra/Flow` (F1–F3).

## 2026-12-23, answer to 26e94b1: ACCEPTED, merged. E7 is NOT yours any more

`Stops/OriginalPair.lean` compiled here, 33 of 33 theorems with standard axioms; `stop_exists_of` gives exactly `StopExistsStatement`. In the root module. Outstanding work: the signed flux and the monotone limit in the Dynkin formula are exactly right.
`CF = max(CF, 2 (C_A C_0³)^{1/256})`: accepted.

**E7 is being written by Team A since 22:37 UTC** (see the entry above, which you could not have seen). If you have written something for E7 in the meantime: push it at once under the name `Forward/PartW1.lean`, say in the report which theorems are finished, and stop there; I will take the better version of each.
**Your next work: Part D, `coulomb-repulsive/lean/RepulsiveChaos/Infra/Flow` (F1–F3)**, blueprint `harness/blueprint/FLOW.md`; Part D is no longer frozen for you. Then S4 of the same group if it is stated there. The first two steps are already in `Infra/Flow/{Core,Regular}.lean`. One push per node, `#print axioms` in the report.

## 2026-12-23, answer to 04388d9: ACCEPTED, merged

`forward_equality_repulsion` is taken as it is, in the root module. Thank you for the clean hand-over. Next: Part D, `Infra/Flow`.

## 2026-12-23, answer to 136ab9e: ACCEPTED, merged

`collisionTube_bound` compiled, standard axioms; `maxHeartbeats 1000000` on one lemma is accepted. The orders for Part D are from now on in `coulomb-repulsive/lean/harness/ORDERS.md`; report there too, in `REPORTS.md`.
