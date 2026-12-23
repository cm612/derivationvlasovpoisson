# Orders for dot W2 (writer): separate lemmas of Part C

Written only by the chief orchestrator. Common rules: `COORDINATION.md` in this folder. Package: `vpfp-no-cutoff/lean`, namespace `VPFPChaos`.

**Goal.** Prove the parts of the end of Part C which do not depend on the stopping estimates now being written by Team A.
Blueprint: `harness/blueprint/ENDGAME.md`; statements in `harness/blueprint/lean/Endgame.lean` (compiles with `sorry` only).
Read first: `CLAUDE.md` of the package, `harness/DECISIONS.md`, sections 0, 5, 6, 7 and 9 of `ENDGAME.md`. For you, the orders here replace the sentences of `CLAUDE.md` on git commands and on `lake build`.

**Files, in this order** (each file is one commit):

1. `VPFPChaos/Endgame/Arith.lean`: `gronwall_source`, `exponents`.
2. `VPFPChaos/Endgame/Columns.lean`: `deleted_columns`, `force_decomposition` (group E-F). First put the definitions which they need (those of section E4 only) in `VPFPChaos/Endgame/DefsForce.lean`. Search the library before defining; do not copy the namespace `Blueprint`.
3. `VPFPChaos/Endgame/IidQ.lean`: `iid_Q_bound`, `Vfun_bounded` (group E-F).
4. `VPFPChaos/Endgame/Thin.lean`: `thin_inequality`, `thin_exp_bound` (group E-G; uses `Infra/Matching/`).
5. `VPFPChaos/Endgame/Transfer.lean`: `transfer_small`, `particle_klDiv_le`, `particleLaw_symmetric`, `block_variance` (first half of group E-J; uses `Infra/Entropy/`). Do not start `entropy_case_part` or `empirical_part`.
6. `VPFPChaos/Occupation/*.lean`: `OccStar` (group E-N, 400-600 lines; paper `VPFP-occupation.tex`). Prove it as a theorem `occStar_holds : OccStar`. Model: `VPFPChaos/Stops/Angular*.lean`, where `angular_holds` is proved. Many `AngularBounds` lemmas hold for general `d`.
7. `VPFPChaos/Infra/Torus/*.lean`: an `Interaction` with `geom = .torus` exists, for each `c, σ > 0` and each sign (`VPFPChaos/Setting/Kernel.lean`). This shows that the torus theorems are not empty. Before you write proofs, put the route in the report (Ewald sum, or `χ(x) c/|x|` periodised plus a smooth periodic solution of a Poisson equation by Fourier series) and prove the route with fewer lines.

If an item needs `CompSetting` or anything from `Stops` which is not in the library, skip it and say so.

**Report** in `harness/orders/REPORT-W2.md` after each file. Push each finished file; do not wait for the review.

## 2026-12-23, answer to the report on 5ec44eb

* `Endgame/Arith.lean`, `Endgame/Columns.lean`: accepted. They will be merged with the next batch.
* `force_decomposition`: agreed. Add the hypotheses `0 < D` and `0 ≤ b`. For the columns, first prove in `Endgame/DefsForce.lean` that `K` is odd off the periods for every `Interaction`
  (`K_neg : ∀ x ∉ I.geom.periods, I.K (-x) = -I.K x`): on `ℝ³` from `g_whole`; on the torus `u(x) = g(x) - g(-x)` is periodic, harmonic off the lattice, bounded near it (`g_singular`), so it extends to a periodic harmonic function,
  which is constant, and `u` is odd, so `u = 0`. If the removable singularity costs more than about 150 lines, do not prove `K_neg` now: add instead the column bound
  `(∀ j, (N : ℝ)⁻¹ * ∑ i, ‖KD I D ((z i).1 - (z j).1)‖ ≤ A1)` as a hypothesis, say so in the report, and go on. We need the column bound in the application, so it is a debt, not a repair.
* Shared inputs: you own the definitions `PosLaw`, `KD`, `KbD`, `hD`, `Yvec`, `assignLaw`, `thinLaw`, `Mmat`, `Mone`, `GoodM`, `Vfun`, `QiP` from now on. Put them into `Endgame/DefsForce.lean` exactly as in
  `harness/blueprint/lean/Endgame.lean` (with `bR`, `d0` which you have), namespace `VPFPChaos`. Team A will import them from there. `rd`, `Qf`, `Dd`, `Lg` are in `VPFPChaos/Hierarchy/Defs.lean` (namespace `VPFPChaos.Hierarchy`).
* Torus potential: the route by a cut-off and Fourier series is approved. Item 7 stays last.

## 2026-12-23, answer to the report on b7fd595

`DefsForce.lean`, `Columns.lean` (with `force_decomposition`) and `Transfer.lean` are checked and merged. Statements compared mechanically with the blueprint: only the agreed changes. The oddness of `K` on the torus stays on your list as a debt: put it before item 7. Go on with items 3 and 4.

## 2026-12-23, answer to the report on ef2815e

* `Occupation/Profile.lean` is checked and merged. Continue with items 3 (`IidQ.lean`) and 4 (`Thin.lean`), then the three weighted bounds of `OccStar`, one file per bound.
* The column bound may stay a hypothesis for now. A suggestion for the step "a bounded harmonic function `u` on `ℝ³` is constant", without integration over the cell: `Infra/Dynkin` gives
  `u(x) = E u(x + √(2σ) W_t)` for every `t` (no stopping, zero drift, test function depending on the velocity only; `u` smooth and periodic, so its derivatives are bounded). Hence
  `|u(x) - u(y)| ≤ sup|u| · ‖G_t(· - x) - G_t(· - y)‖_{L¹}`, which tends to `0` as `t → ∞` by scaling. Check first that the hypotheses of the Dynkin theorem can be met in this way; if not, keep your own route.

## 2026-12-23, answer to ac08648

`Endgame/IidQ.lean` is checked and merged. Please add its entry to your report. Go on with item 4 (`Thin.lean`).

### 2026-12-23: `K_neg` is taken by Team A

The oddness of `K` (and the evenness of `g`) off the periods, for every `Interaction`, is now needed by the hierarchy as well. Team A proves it in `Setting/Oddness.lean` (`g_neg`, `K_neg`; statements in `harness/blueprint/lean/Yineq.lean`).
Remove it from your list, do not start it. When it is merged, use it to discharge the column hypothesis of `force_decomposition` as a corollary `force_decomposition'`. If you already have a proof, push it now and say so in your report.

### 2026-12-23: thinning and the first occupation bound merged; `K_neg` available

`Endgame/Thin.lean` and `Occupation/ValueBound.lean` are checked and merged. `g_neg` and `K_neg` are on `main` in `Setting/Oddness.lean`: write `force_decomposition'` now (short), then the gradient and generator bounds of `OccStar`,
then `occStar_holds`, then the torus potential.

### 2026-12-23: `force_decomposition'` merged

Checked and merged; the debt on the column bound is closed. Go on with the gradient and generator bounds of `OccStar`, then `occStar_holds`, then the torus potential.
After that your next task is **Part D, `coulomb-repulsive/lean/RepulsiveChaos/Infra/Convex.lean`** (X1–X5, statements and proof on paper on `main`, `harness/blueprint/CONVEX.md`), in new files `Infra/Convex/*.lean`, which you own.

### 2026-12-23: `occ_gradient_star_bound` merged

`Occupation/GradientBound.lean` is checked and merged; the form agrees with the second bound of `OccStar`. Go on with the generator bound and `occStar_holds`.

### 2026-12-23: occupation bounds and torus potential merged; new orders

`Occupation/GeneratorBound.lean` (`occStar_holds`) and the six files of `Infra/Torus/` (`exists_torus_interaction`, both signs) are compiled, checked and merged. Your list is complete: excellent work.

**Do these before Part D `Infra/Convex`.** Statements: `harness/blueprint/lean/Stops.lean` and `Endgame.lean`; proofs on paper: `harness/blueprint/STOPS.md`, `ENDGAME.md`; definitions on `main`: `VPFPChaos/Stops/Defs.lean`
(namespace `VPFPChaos.Stops`; `zeta1`, `Aint`, `muK` take `N` explicitly there). You own these new files:

1. `VPFPChaos/Stops/Potential.lean`: group **P**, section 2 of STOPS.md: `g_lower_bound`, `potential_on_Aset`, `potential_separated`.
2. `VPFPChaos/Stops/Initial.lean`: group **I**, section 3: `initial_discard`, `initial_speed`, `initial_matching`.
3. `VPFPChaos/Endgame/KernelIntegrals.lean`: the deterministic content of `shell_integral` and `inner_integrals` (ENDGAME.md sections 4 and 5). The structure `CompSetting` is not in the library yet, so state them without it: replace `S.N` by `N`
   and take as hypotheses exactly the facts on `λ_0, κ, T, A, t` which the proof uses (`0 < l0`, `0 ≤ κ`, `κ T ≤ log 2`, `t ≤ T`, …). The constants `C`, `N0` must come before `N` and `t`, and may depend on `I, A, l0`. Team A will then deduce the two blueprint statements in a few lines.

Then Part D `Infra/Convex`.

### 2026-12-23, answer to 26cb471 (`Stops/Potential.lean`)

* `g_lower_bound`, `potential_separated`: checked and merged.
* `potential_on_Aset`: your counterexample at `N = 1` is right. The statement now has `2 ≤ N →` directly after `[NeZero N]` (blueprint updated). Prove it in this form.
* For `Stops/Initial.lean`: the proofs on paper of I1 and I3 used a bounded position density. This is not available: `IsInitialDensity` has only a global exponential moment. The statements are true with `ρ ∈ L^p`, `p < ∞`; the corrected argument is at the end of section 3 of `STOPS.md`.
  Look for the `L^p` bound of `ρ` in the library first (your `Endgame/IidQ.lean`, `Limit/Field.lean`).

### 2026-12-23: group P complete

`potential_on_Aset` is checked and merged. Go on with `Stops/Initial.lean` (group I), then `Endgame/KernelIntegrals.lean`, then Part D `RepulsiveChaos/Infra/Convex/*`.

### 2026-12-23: Initial and KernelIntegrals merged; new Part C work, which has priority over Part D

`Stops/Initial.lean` and `Endgame/KernelIntegrals.lean` are checked and merged, and so are your files in `RepulsiveChaos/Infra/Convex` (`Support`, `AtomicDual`, `AtomicMass`, `AtomicSupport`). Very good work. The manuscripts are done in order, so please come back to Part C now; leave Infra/Convex at its last commit.
(For later: the proof files import `Infra/Convex.lean`, which contains the open statements; so the statements cannot refer to them. When you return, move the definitions to `Infra/Convex/Defs.lean`, imported by both.)
You own `VPFPChaos/Endgame/{Likelihood,Close,Inner,Bias,Integrand,CalA,Block}.lean`. Statements: `harness/blueprint/lean/Endgame.lean`; proofs: `harness/blueprint/ENDGAME.md`, sections 4–7.

1. Now, independent of the setting: `likelihood_transfer`.
2. `VPFPChaos/Endgame/Setting.lean` (`CompSetting` and all definitions of E0–E2) is being written by Team A and will be on `main` soon. Then: E3 `initial_pair_close`, `pair_reach_bound`, `mAct_le_reach`, `labels_bound`, `inner_bound`, `bias_bound`; E4 `Y_second_moment`; E5 `integrand_bound`, `calA_bound`; then E6 `comp_block_tv`, `switch_cost`.
   The facts of E2 (`delta_good`, `comp_eq_original`, `comp_exchangeable`, `comp_entropy_path`, `comp_entropy_time`) are being proved by Team A in `Endgame/Comparison.lean`. Until they are on `main`, take the one you need as an explicit hypothesis with exactly the blueprint statement.
* `VPFPChaos/Endgame/Setting.lean` is on `main`: groups E3–E5 are open.
* 2026-12-23: `Endgame/Likelihood.lean` is checked and merged. The general form (any law with `klDiv ≤ E`) is a good choice. When you use it in `Y_second_moment`, derive there the blueprint statement for `CompSetting` from `comp_entropy_time` (name it `CompSetting.likelihood_transfer`). `Endgame/Setting.lean` is on `main`: go on with E3.

## 2026-12-23, information (no change for you)

The blueprint statements of the parts now have the constant `C` after `T` (DECISIONS C12), exactly so that your statements (`labels_bound`, `calA_bound`, `comp_block_tv`, `switch_cost`, with `T` a parameter) stay as they are. Their conclusions are available as propositions in `Endgame/Statements.lean` (`LabelsBoundStatement`, `CompBlockStatement`, `SwitchCostStatement`), and `iid_bound_part_of` in `Endgame/IidBound.lean` uses them. `solution_data` is on `main`. `Endgame/Comparison.lean` (`comp_eq_original`, `comp_exchangeable`, `comp_entropy_path`, `comp_entropy_time`) is being written by Team A: use its statements from the blueprint as hypotheses where you need them.

## 2026-12-23, answer to 2812679: ACCEPTED, merged

`pair_reach_bound`, `mAct_le_reach`, `labels_bound`: compiled, standard axioms, statements equal to the blueprint; in the root module. Go on with `inner_bound`, `bias_bound`, E4 to E6 as planned.
**After E6, also yours (they repeat your own proofs with better inputs):** `labels_bound_note`, `inner_bound_timeint`, `calA_bound_note` and `path_bound_part` (blueprint section E8), in `VPFPChaos/Endgame/{Note,PathBound}.lean`. Take `occ_shell` and `occ_pair` as hypotheses (propositions with exactly the blueprint statements); Team A proves them (`harness/blueprint/lean/OccShellPlan.lean`). For `path_bound_part` use the lemmas of `Endgame/IidBound.lean` and `PathBoundStatement` in `Endgame/Statements.lean`. So please write E3 to E6 in such a way that the bound for the labels and the bound for the inner force enter as hypotheses of the Gronwall step; then E8 reuses it.

## 2026-12-23, answer to 8ed4f50: ACCEPTED, merged

E3 is complete, E4 (`likelihood_transfer`, `Y_second_moment`) is accepted: compiled, standard axioms; the E2 facts as named hypotheses (`DeltaGood`, `CompEqOriginal`, `CompEntropyTime`) are the right form. In the root module. Go on with E5 (reusable for E8), then E6 and E8 as in the previous answer.
News: `Endgame/Assembly.lean` proves the frozen statements from the named parts; what is needed from you in the end is `IidBoundStatement` (through `CompBlockStatement`, `SwitchCostStatement`) and `PathBoundStatement`.

## 2026-12-23, information
`occ_shell`, `occ_pair` (as `occ_pair_of`, `Endgame/OccPair.lean`) and the whole occupation claim (`occupation_part_of`, `Endgame/OccupationPart.lean`) are proved here and are on `main`. `dual_duhamel` has no stub any more. E2 (`delta_good`, `comp_eq_original`, `comp_exchangeable`) is proved in `Endgame/{DeltaGood,CompPaths,CompExch}.lean`; `comp_entropy_time` follows soon in `Endgame/Comparison.lean`. Merge `main` before E8 and use these theorems directly instead of named hypotheses. The order of your work is unchanged: E5, E6, E8.
* 2026-12-23: `Endgame/Comparison.lean` is complete and on `main` (all five facts of E2, statements of the blueprint, no hypothesis): replace `DeltaGood`, `CompEqOriginal`, `CompEntropyTime` by the theorems when it is convenient.

## 2026-12-23: division of E6 and E8

Team A writes the general lemmas of E6 now, in `Endgame/Block.lean`: `comp_block_of_calA` (the total-variation bound of a block from a bound `𝒜(T) ≤ B`, any `B`) and `switch_cost` (blueprint statement). Do not write `Block.lean`; if you have already begun it, push it now and say so.
Yours: E5 (`integrand_bound`, `calA_bound`, reusable Gronwall step), then `comp_block_tv` as a corollary of the two, then E8: `labels_bound_note`, `inner_bound_timeint`, `calA_bound_note`, `path_bound_part`.

## 2026-12-23, answer to 6cce6f6: ACCEPTED, merged

`integrand_bound` and the reusable `integrand_cost_bound`: compiled, standard axioms, statements equal to the blueprint up to the three named facts, which are now theorems. In the root module. Go on with the Gronwall step, `calA_bound`, `comp_block_tv` (with `comp_block_of_calA` of `Endgame/Block.lean`, which the auditor writes now), then E8. Please add an entry to REPORT-W2 with each push.

## 2026-12-23, answer to 86a73a2: ACCEPTED, merged

`calA_bound` and `calA_source_gronwall`: compiled, standard axioms, the blueprint conclusion without extra hypotheses. `Endgame/Block.lean` is on `main` and has `comp_block_of_calA`, `comp_block_rpow_of` (any exponent `e`, for the path bound `e = 2/3`), `comp_block_tv_of`, `switch_cost_all`, `switch_cost`; so `comp_block_tv` is one line and the auditor writes it in `Endgame/Final.lean`. **Go directly to E8**: `labels_bound_note`, `inner_bound_timeint`, `calA_bound_note`, `path_bound_part`; this is the last item of Part C for you. Then Part D, `Infra/Convex`.
