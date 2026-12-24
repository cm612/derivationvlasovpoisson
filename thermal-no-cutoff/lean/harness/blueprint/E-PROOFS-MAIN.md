# E-PROOFS-MAIN: proof plan of the 69 open main statements of Part E (Gate E2b)

Companion Lean files: `lean/{Partition,Stop,Chaos,Paths,Final}Proofs.lean` (statements with `sorry`, compiled; assemblies of
the frozen statements PROVED wherever short).  Conventions as in `E-PROOFS.md`: sizes are Lean lines, `[R]` = risky or at the
150-line limit, "proved" = proved in the plan file, the writer copies the body.  Infrastructure (`Infra/*`, `Setting/*`) is used as
given.  Names `X_of_plan` in the plan files are the frozen statement `X` re-proved from the plan lemmas.

Cross-block hypotheses decided by the coordinator (exact forms, Flow block must export them, no equilibrium):
* `flow_energy_const : survives g s t Z -> hamiltonian g s (liveFlow g s t Z) = hamiltonian g s Z` (N >= 2, both signs);
* `live_distinct : survives g s t Z -> forall i j, i != j -> (liveFlow g s t Z i).1.val - (liveFlow g s t Z j).1.val not in singularSet g`.
In `PartitionProofs.lean` they appear as the plan lemmas `flow_energy_const`, `live_distinct` (sorry; proved in the Flow block).

## 0. Truth check (edge cases and verdicts)

### 0.1 Partition block (14 statements): all TRUE as stated, no counterexample, no missing hypothesis

* `markedLaw_facts`: needs `probabilityDensity` (for `mu_probability`); `if i < k then dirac else mu` is a probability for every `i`; clause 3 needs `beta > 0` only through `phaseLaw` being a probability measure with position marginal `mu` (Maxwell normalisation).  OK for `N = 0, 1` too.
* `fixed_marks_partition`: TRUE.  `C` after `(g, Cρ, s, k)`: correct, the constant is `exp(s C₂/a + 2 s k C₁ a² + C₃ s² C₁ a)` with `a(s)`.  `s = 0` gives `1 <= C`.  `k = N` (no free coordinate) fine: `Measure.pi` over `Fin 0` is Dirac, `Bkernel = 0`.  `MarksDistinct` is exactly what is needed: with coinciding marks `green g 0` is the junk value, and the decomposition `green = smooth + short + c` fails at that pair; free coordinates coincide with a mark or with each other only on a null set (`mu` has a density).  The bound `h° >= -2b` for every pair with a mark gives the `-2kb` (not `-2kb/N`): `<= kN` pairs times `q`.  Uniform in the trap marks because `smooth_B_lower` holds for ALL arrays.
* `split_kernel`: TRUE, `C` universal (`C = 4` suffices), `N₀ = N₀(a)` is necessary and sufficient (`Phi_a <= C/a <= N` for `h >= 0`; `C/a² <= N²` for the Lipschitz bound; `2a >= 1/N` for the support).  At the singular set the value `hKernel 0 = N - Phi_a(0)` is consistent with the closed form `h = min(1/r, N) - Phi_a`.  Evenness and the clause `shortGreen = h + j` hold for all `N` by definition (off `r = 0`), the inequality `h <= shortGreen` needs `j >= 0` only.  Lipschitz: for ALL `x, y : Pos` including the torus, because on the torus `h` is a sum of translates with supports of diameter `4a < 1/4` and `|h| <= N`.
* `jKernel_potential`: TRUE for every `N >= 1` (also `N = 1`: `q = 1`, the torus cell has diameter `< 1`, so `r < q` is the whole cell and `∫_cell 1/d <= C₀`).  `C = Cρ C₀`, uniform in `ρ`.  Integrability is automatic (finite lintegral of a nonnegative measurable function).
* `hKernel_data`: TRUE; `N₀` taken from `split_kernel`; `b, v` come from `green_split` through `0 <= h <= shortGreen` `mu`-a.e. (the exceptional fibre `{y : x - y in singularSet}` is null).
* `split_decomposition`: TRUE and needs NO `N₀`: `shortGreen = h + j` off the singular set is the definition of `hKernel`; the only place where `N` enters is `|B_j - J| <= C`, true for every `N >= 1` (`q (N-1) N C q² + q N(N-1)/2 C q² <= 2C`).  `0 <= J` since `j >= 0` (`le_max_right`).
* `repel_energy_bound`: TRUE.  Hidden hypothesis not visible in the statement: energy conservation along the trajectory must be available WITHOUT an equilibrium (no `ρ` in the statement; for the trap with a given `ω` an `Equilibrium` need not exist), so `flow_likelihood` cannot be used; hence the exported `flow_energy_const`.  Second clause uses `green x >= 1/d(x) - C` (trap `invRadius`; torus `TorusGreenSpec.singular` near the lattice, `green_bounds` away).
* `repel_global`: TRUE, assembled from `repel_energy_bound`, `finite_lifetime_close`, `live_distinct` and `geometry_facts` (`distance = 0 <-> singular`).  The case `d = 0` (junk `0⁻¹ = 0`) is excluded by `live_distinct`; the choice `b = 1/(|K|+1)` avoids sign discussions.
* `gibbs_variational`: TRUE and PROVED (15 lines); `hf : Measurable f` unused; `hkl ≠ ⊤` gives `P ≪ Q` and integrability of `llr`; `Q` probability makes `∫ e^f dQ > 0`.
* `repel_entropy_identity`: TRUE.  Integrability of `B(X(0))`, `B(X(t))` needs `ℋ ∈ L¹(initialLaw)` (trap: Gaussian moment of `W` against `ρ <= C exp(-β W + β|U|)`, from `Equilibrium.gibbs`); sign check: for `σ = -1`, `log dF/dQ(Y) = -β(B(Y) - B(X(0)))`, `H = β E B(0) - β ∫ B dF` as in the paper.  The cemetery has `F`-mass zero because the flow is global a.e. (`repel_global`, `laws_probability` clause 4).
* `laws_symmetric`: TRUE and PROVED; for `initialLaw G = 0` the conditioned measure is `0` and is trivially symmetric.
* `repel_kl_bound`: TRUE; `C = C(g, β, Cρ)` independent of `ρ, N, t`; `H <= 2β E_Q B + log E_Q e^{-2βB}` (the two Gibbs steps combine by linear algebra, checked in Lean).
* `block_marginal_tv`: TRUE and PROVED (`n = N/k`, `N <= 2 k n` since `k <= N`; Pinsker in the `L¹` normalisation of Mathlib `tvDist`, which is why the frozen statement divides by `2`).  Only `IsProbabilityMeasure (phaseLaw ..)` is needed from the equilibrium.
* `repel_marginal_tv`: TRUE and PROVED, `C' = sqrt C`.

Remarks for the frozen files: (a) `Partition/Repulsion.lean` does not import `CoulombCutoff.Infra.Probability.{Superadditivity,Pinsker,Entropy}`; they are needed by `block_marginal_tv` and must be added (the coordinator adds them).  (b) In the plan file `gibbs_variational_proof` is the frozen statement with the same type.

## 1. Routes, splits and sizes (Partition)

File `lean/PartitionProofs.lean` (796 lines, 27 plan lemmas, no error).  "proved" below means a complete proof is in the plan file.

| frozen | plan lemmas (Lean names) | status / new lines | risk |
| --- | --- | --- | --- |
| `markedLaw_facts` | `pm_prob`, `pm_zero`, `pm_positions` (proved), `pm_phase_fst` | `phaseLaw.map fst = mu`: `phaseMeasure = positionMeasure.prod volume`, `withDensity` of a product density, `Measure.map_fst_prod`, `integral maxwell = 1` (`equilibrium_regular`); 30 | no |
| `fixed_marks_partition` | `fm_tail_law`, `fm_bkernel_tail`, `fm_marks_lower` (proved), `bk_measurable` (proved), `fm_ae_posDistinct`, `bg_eq_smooth_add_short`, `fm_kernelData_short`; assembly `fixed_marks_partition_of_plan` proved (60 lines, shows the constants) | 60 + 40 + 40 + 60 + 40 = 240 | `fm_tail_law`, `fm_bkernel_tail` [R] (`Fin.natAdd`/`castLE` bookkeeping, `Measure.pi_map_pi` after splitting the product) |
| `split_kernel` | `sk_hKernel_trap_eq`, `sk_phi_bounds`, `sk_trap`, `sk_torus_periodise`, `sk_torus`; case split `split_kernel_of_plan` proved | 25 + 130 + 80 + 60 + 60 = 355 | `sk_phi_bounds` [R] (differentiation under the integral sign), `sk_torus_periodise`, `sk_torus` [R] |
| `jKernel_potential` | `jp_lintegral`; `jKernel_measurable` and the assembly `jKernel_potential_of_plan` proved | 100 | `jp_lintegral` [R] (torus unfolding) |
| `hKernel_data` | `mu_ae_not_singular`, then `hKernel_data_of_plan` (sorry, 60 lines: fields of `KernelData`) | 80 | no |
| `split_decomposition` | `sd_short_eq`, `sd_bj`, (shared `bg_eq_smooth_add_short`); assembly `split_decomposition_of_plan` proved | 100 | no |
| `repel_energy_bound` | `flow_energy_const`, `live_distinct` (Flow block), `re_live_distance_eq` (5), `re_hamiltonian_bounds` (60); assembly proved | 65 | no |
| `repel_global` | assembly `repel_global_of_plan` proved from the frozen `repel_energy_bound`, `finite_lifetime_close` | 0 | no |
| `gibbs_variational` | `gibbs_variational_proof` proved | 0 | no |
| `repel_entropy_identity` | `rei_llr_ae`, `rei_B_integrable`, `rei_B_flow_integrable`, `rei_hamiltonian_integrable`; assembly proved | 120 + 50 + 50 + 70 = 290 | `rei_llr_ae` [R] (rnDeriv of `withDensity`, injectivity of the flow, identification `Q = initialLaw.map inl`), `rei_hamiltonian_integrable` [R] (trap Gaussian moment) |
| `laws_symmetric` | proved | 0 | no |
| `repel_kl_bound` | `rk_gibbs_on_F`, `rk_EB`, `rk_exp_moment`; assembly proved | 70 + 40 + 50 = 160 | `rk_gibbs_on_F` [R] (killed-space bookkeeping) |
| `block_marginal_tv` | proved (uses Part A `CoulombCutoff.klDiv_marginal_mul_le`, `tvDist_le_sqrt_klDiv`) | 0 | no |
| `repel_marginal_tv` | proved | 0 | no |

Notes for the writers.
* The key simplification of `split_kernel` (my addition to the paper): on the trap `h = min(1/|x|, N) - Φ_a(x)`, so Lipschitz is `N² + C/a²` and no gradient case analysis is needed; the torus is a sum of translates (`sk_torus_periodise`).
* `bg_eq_smooth_add_short` and `fm_kernelData_short` are shared with `partition_estimate` (OJ2 of E-PROOFS.md: `oj_split_ae`, `oj_kernelData_short`); the first writer exports them.
* `jKernel_potential` and `fm_*` need `mu_ae_not_singular` (HD1) as well.
* Lean traps found: `exact hcc.comp (continuous_id.prodMk continuous_const)` times out on `Pos`; write `have := hcc.comp (continuous_id.prodMk (continuous_const (y := (0 : Pos)))); exact this`.  Proving `Measurable (fun X => Bkernel ν h N X)` needs `simpa [Function.comp_def, Function.uncurry]` after `hc.comp`.

## 0.2 Truth check of the Stop block (all 25 statements read; 24 TRUE, 1 DEFECT)

**DEFECT, `lowEnergy_work` (Stop/Work.lean): quantifier order.**  `N₀` is chosen after `ρ` (`(ρ : Position g → ℝ) : ∃ N₀ ...`), so it may depend on `ρ`.  `lowEnergy_exit` needs `N₀` uniform in `ρ` and cannot use the statement as written.  The real proof gives `N₀` independent of `ρ` (only `relEnergy_deriv` is used, which has no `ρ`).  Required fix: `∃ N₀, ∀ ρ, ...`.  The plan carries the uniform version as `lowEnergy_work_unif`.

Remarks on true statements (none changes a statement):
* `stopTime_facts`: item 1 needs `finite_lifetime_close` with `b = q²` and `InitGood` giving distinctness; item 2 needs `M > 0` (given); item 3 needs no `InitGood`; the infimum of item 5 is attained because the stop set is closed inside the survival interval.  `hKernel` is continuous for every `N ≥ 1` because `h = min(1/r, N) - Φ_a`.
* `row_estimate`: (1) holds for ARBITRARY marks since `h` is bounded; (2) uses `N^Y ≤ 1 + Y log N + N Y²`; (3) uses the shifted kernel `smoothGreen + C/a ≥ 0`, restriction void.
* `transfer_estimate`: `C` independent of `a, M, A, t` because `split_decomposition` has a constant independent of `a` and no `N₀`.
* `maxwell_integral`: both signs fine (repulsion has prefactor `≤ 1`).
* `marked_bound`: distinctness only avoids the junk value `q/0 = 0`.
* `lowEnergy_work`: `e ≥ -1/2` at `r = 2q` holds for `σ = +1`; for `σ = -1`, `e ≥ 0` and `LowEnergy` is empty.  At `t = 0` `LowEnergy` is impossible (`r > 4q`, `e ≥ -1/4`), so `t > 0` even for `M = 0`.
* `crossing_estimate`: `closeEncounter` has `t ≤ τ` (not strict); the Markov step integrates over `[0, τ)` and the point `u = τ` is null (`exit_markov` takes `ofReal t ≤ stopTime`).
* `twoPairs_exit`: before `τ` at most one pair is within `2q`, which is what `velocity_integration` needs while both distances are `≤ 3q`.
* `L_exit`: `∫_0^∞ e^{-2 M e^{At}} dt ≤ e^{-2M}/(2MA)` needs `A ≥ 1`; take `A₀ := max(A₀', 1)` (statement is existential in `A₀`, OK).
* `R_lipschitz_flow`: the Lipschitz constant of `hKernel` is `N² + C/a²`; `≤ 2N²` for `N ≥ N₀(a)` (this is why `N₀` follows `a`).  `distance` is 1-Lipschitz by `geometry_facts` 10, 11.
* `R_exit`: reaching `100` from `≤ 50` is only paid for on `{R > 50}` (last time `R = 50`); without the indicator there is no `N^{-15}` gain.
* `initial_failure`: for `M ≤ 2 C₁` the right side is `≥ 1` after enlarging `C`, so only large `M` matters.

## 1.2 Stop block: routes, splits, sizes

File `lean/StopProofs.lean` (926 lines, 0 errors, 41 sorry).  `exit_markov`, `chernoff_abs`, time-weight arithmetic, `lowEnergy_exit_of_plan`, `closeReach_exit_of_plan`, `stop_le_subset`, `loss_explicit_of_plan`, `row_estimate_of_plan` are PROVED.

| frozen | plan lemmas | new lines | risk |
| --- | --- | --- | --- |
| `stopTime_facts` | none (direct, 6 items) : `finite_lifetime_close`, `local_particle_flow` continuity, `flow_measurable`, closedness of (i)-(iv), countable mesh for measurability | 250, split by item into 3 files-worth lemmas if needed | measurability/symmetry [R] (supremum over a countable mesh; `path_events_measurable` of Flow is the same device) |
| `row_estimate` | `row1_marks_bound` 50, `row1_restriction_void` 30, `row1_small_a` 80, `row2_power_moment` 80, `row2_small_a` 40, `row3_all_a` 60; assembly proved | 340 | `row2_power_moment` [R] (independent row, `Measure.pi` after fixing one coordinate) |
| `transfer_estimate` | `tf_pointwise` 30, `transfer_estimate_of_plan` 45 (uses `sublaw_density`, `flow_volume`) | 75 | image bookkeeping [R] |
| `maxwell_integral` | direct (polar coordinates, `u = |w|²/4 - (S-1)`; Mathlib `integral_gaussian`, `Real.Gamma`); no split | 80 | no |
| `velocity_integration` | `initialLaw_split` 40, `jval_eq_sfun_sub_one` 15, `vi_velocity_integral` 100 (+ rotation / conditional split), assembly from `transfer_estimate`, `initialLaw_split` (Tonelli) 40 | 200 | `vi_velocity_integral` [R] (Gaussian change of variables with index bookkeeping) |
| `l2_bound` | `ball_integral` (shared), `sfun_pow_le` 15; Hölder `ENNReal.lintegral_mul_le_Lp_mul_Lq` with `(8, 8/3)` | 70 | no |
| `marked_bound` | `marked_pair` 60 (shared), `sfun_pow_le`; assembly 40 | 100 | no |
| `relForce_bound` | `rf_gradient_green` 30 (`green_bounds`, GB/GC lemmas), algebra 30 | 60 | no |
| `relEnergy_deriv` | direct: smoothness of `distance` for `r ≤ 2q < R` (`nearRepresentative`), `HasDerivWithinAt` of `‖w‖²/4 - σ q/r`; `ẇ = -2σ q x/r³ + F` from `TrajectoryOn` | 80 | no |
| `work_estimate` | `work_pointwise` 120 [cut into `we_pair`, `we_sum`], `work_estimate_of_plan` 25 | 145 | `work_pointwise` [R] |
| `lowEnergy_work` | `lowEnergy_work_unif` (fixed order) cut into `lw_entry`, `lw_energy`, `lw_ftc` (`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`) | 80 | right-derivative FTC / `ofReal` bookkeeping [R] |
| `lowEnergy_exit` | proved (`exit_markov`) | 0 | no |
| `crossing_estimate` | `crossing_det` 60, `annulus_pointwise` 70, `crossing_estimate_of_plan` 40 | 170 | `crossing_det` [R] (absolutely continuous distance) |
| `closeReach_exit` | proved from `crossing_estimate` | 0 | no |
| `twoPairs_exit` | `twoPairs_det` 50, `twoPairs_pointwise` 100; assembly (`exit_markov`, `N4q5`) 30 | 180 | `twoPairs_pointwise` [R] |
| `L_derivative` | `smoothRowPotential_gradient` 30 (`hasFDerivAt_integral_of_dominated_of_fderiv_le`), `lvalLift_liveFlow` 10, `Ldot_formula` 60 | 100 | no |
| `L_gradient_moments` | `lg_row` 80 (Part A `bernstein_signed_vector`), `lg_jensen` 15 (`convexOn_exp.map_sum_le`), `gauss_mgf_vel` 50 (`mgf_gaussianReal`), `lg_marked` 60 | 205 | `lg_row`, `gauss_mgf_vel` [R] |
| `L_exit_variation` | `lev_real` 45 + continuity of `Ldot ∘ liveFlow` 25 | 70 | right-derivative FTC [R] |
| `Ldot_tail_noJump` | `ltn_cauchy_schwarz` 35, assembly from `transfer_estimate` 30 | 65 | no |
| `Ldot_jump` | `ldot_jump_core` 60, assembly 30 | 90 | [R] |
| `L_exit` | assembly (`exit_markov`, `L_exit_variation`, `Ldot_tail_noJump`, `Ldot_jump`; `∫e^{-K} ≤ e^{-2M}/2` for `A ≥ 1`) | 80 | no |
| `R_lipschitz_flow` | `R_lipschitz_positions` 40, `path_length` 35 (Part A `dist_le_of_solutions_Icc` pattern), assembly 15 | 90 | no |
| `R_exit` | `R_exit_det` 40, `R_exit_pointwise` 35 (`l2_bound`, `RowEstimate (2)`), assembly (`exit_markov`) 30 | 105 | no |
| `initial_failure` | `chernoff_abs` (proved), `if_cover` 25, `if_close_pair` 25, assembly 40 | 90 | no |
| `loss_explicit` | `loss_explicit_of_plan` proved | 0 | no |

Notes for the writers.
* `workDensity_measurable` (needed by `exit_markov`) is an extra plan lemma, 40 lines, `[R]` (Borel measurability of `gradient (green g)` off the singular set).
* `ball_integral` (shared by `marked_bound`, `l2_bound`, `work_estimate`, `crossing_estimate`, `twoPairs_exit`, `Ldot_jump`, `initial_failure`) must be written FIRST.  Trap: Part A `CoulombCutoff.integral_rpow_norm_ball` (Infra/Potential/LocalIntegrability.lean) is stated on `CoulombCutoff.Pos`; copy it.
* Imports used by the plan file: `ThermalChaos.Stop.Loss`, `ThermalChaos.Infra.Flow`, `ThermalChaos.Partition.Split`.

## 1.2b Stop block: writer packages (order)

(`lowEnergy_work` is now frozen in the uniform form `∃ N₀, ∀ ρ`, so `lowEnergy_work_unif` below IS the statement.)  Sizes are new lines.  Rule: a proof file for statement file X imports `Defs`, all `Infra`/`Setting` and the statement files BEFORE X in the import chain; the plan file imports `Stop.Loss` only to compile assemblies, a proof file must not.

| package | content | lines | needs |
| --- | --- | --- | --- |
| **ST-0 (prelude, first)** | `ball_integral`, `sfun_pow_le`, `jval_eq_sfun_sub_one`, `marked_pair` (p up to 3/2, see Chaos), `initialLaw_split`, `workDensity_measurable`, `rf_gradient_green`, `R_lipschitz_positions`, `path_length`; copy `exit_markov`, `chernoff_abs`, `tw_*`, `N2q3`, `N4q5` (already proved in `StopProofs.lean`) | ~350 | Setting, Infra (`green_bounds`, `geometry_facts`), Part A `integral_rpow_norm_ball` |
| **ST-1 (rows)** | `row_estimate`: `row1_marks_bound`, `row1_restriction_void`, `row1_small_a`, `row2_power_moment`, `row2_small_a`, `row3_all_a` | ~340 | Partition (`hKernel_data`, `fm_tail_law`), `one_sided_exponential` |
| **ST-2 (stopping time)** | `stopTime_facts` (6 items) + `initial_failure` (`if_cover`, `if_close_pair`) | ~340 | Partition `split_decomposition`, Infra Flow; `initial_failure` needs ST-1 and `ball_integral` |
| **ST-3 (smooth energy I)** | `L_derivative` (`smoothRowPotential_gradient`, `lvalLift_liveFlow`, `Ldot_formula`), `L_gradient_moments` (`lg_row`, `lg_jensen`, `gauss_mgf_vel`, `lg_marked`), `L_exit_variation` (`lev_real`) | ~375 | `green_split`, Part A `bernstein_signed_vector`; independent of ST-1 |
| **ST-4 (transfer, velocity)** | `transfer_estimate` (`tf_pointwise`, assembly), `maxwell_integral`, `l2_bound`, `marked_bound` | ~325 | ST-0, ST-1, ST-2 (`stopTime_facts`) |
| **ST-5 (velocity integration, forces)** | `velocity_integration` (`vi_velocity_integral`, assembly), `relForce_bound`, `relEnergy_deriv` | ~340 | ST-0, ST-4 (`transfer_estimate`, `maxwell_integral`) |
| **ST-6 (work, flux)** | `work_estimate` (`work_pointwise`, assembly), `lowEnergy_work`, `lowEnergy_exit`, `crossing_estimate` (`crossing_det`, `annulus_pointwise`), `closeReach_exit` | ~370 | ST-5, `marked_bound` |
| **ST-7 (two pairs, R)** | `twoPairs_exit` (`twoPairs_det`, `twoPairs_pointwise`), `R_lipschitz_flow`, `R_exit` (`R_exit_det`, `R_exit_pointwise`) | ~375 | ST-5, ST-4 (`l2_bound`), ST-1 |
| **ST-8 (smooth energy II, loss)** | `Ldot_tail_noJump` (`ltn_cauchy_schwarz`), `Ldot_jump` (`ldot_jump_core`), `L_exit`, `loss_explicit` (proved assembly) | ~340 | ST-3, ST-4, ST-5, ST-6, ST-7, ST-2 |

Tiers for max 4 writers: tier 1 = ST-0, ST-1, ST-2 (without `initial_failure`), ST-3; tier 2 = ST-4, then ST-5; tier 3 = ST-6, ST-7, `initial_failure`; tier 4 = ST-8.  (ST-4 and ST-5 are sequential, ST-6 and ST-7 are parallel.)

Quantifier-order audit of the Stop block (thresholds and constants uniform in `ρ` where a later statement needs it): all statements put `N₀` before `∀ ρ` except the one defect already fixed (`lowEnergy_work`).  `velocity_integration` has `N₀` after `a` and before `ρ` (OK, `a` is fixed in all later uses); `R_lipschitz_flow` has `N₀` after `a` (needed, constant `C` before `a`); `L_exit` has `C, N₀` after `A` (OK: `A` fixed once in `loss_explicit`); `transfer_estimate` has no `N₀`.

## 0.3 Truth check of the Chaos block (9 statements: 9 TRUE, 2 route gaps, no defect)

* `attractionConclusion_iff`, `attraction_conclusion_of_common_set`: proved in the library.
* `common_event_mass`: TRUE.  `κ₀` is chosen after the loss constants `(c, C)` (`κ₀ ≤ 1/(12(C+1))`), `N₀` after `κ` (needed: `1 ≤ M_* = ⌊κ log N⌋` only for `log N ≥ 1/κ`), uniform in `ρ`.  `E[m 1_𝒢] ≤ 1 + Σ_{j ≤ M_*} P(𝒢_jᶜ)` is bounded because each term is `≤ C e^{-cj} + C e^{Cj}/N` and `M_* e^{C M_*}/N ≤ N^{-11/12} log N`.
* `jump_mean`: TRUE.  `S^{1/2} J ≤ Σ 1_{r<q}(q/r)^{3/2}` needs `p = 3/2`, which the frozen `marked_bound` does not offer (`p ∈ {1/2, 1}`): the plan widens `marked_pair` to `p ≤ 3/2`.
* `likelihood_bound`: TRUE for both signs (`-βJ ≤ 0` kept as `σβJ`).  Distinctness at `t = 0` is `InitGood` (`τ > 0`), at time `t` it is aliveness.
* `common_set_entropy`: TRUE for attraction only (the Gibbs variational step uses `+β D`, and `R ≤ 100` on the support).  The entropy is finite for fixed `N` because on `𝒢` all distances are `≥ q²`, so `D, J, dP_t/dQ` are bounded; this finiteness is what allows absorbing half of `H`.
* `marginal_tv_common_set`: TRUE (mixture bound `≤ P(𝒢ᶜ)`, then `block_marginal_tv` with `C₁ = C`).
* `long_time_entropy`, `long_time_mass`: TRUE; `A > 0` is essential (`Tlong` has `A⁻¹`), `N ≥ 3` makes `log log N > 0` (`Tlong_pos`).
* **Route gap 1 (`long_time_tv`)**: the frozen route says "`marginal_tv_common_set` with `C₁ = C√log N`", but that statement requires `P(𝒢ᶜ) ≤ C N^{-α}`.  In the long-time case the discarded mass is only `o(1)` (`~ e^{-cκ√log N}`, not polynomial).  Fix: the generalised `marginal_tv_general` (error `P(𝒢ᶜ)` arbitrary), from which `marginal_tv_common_set` is a 6-line corollary (proved in the plan).
* **Route gap 2 (`long_time_entropy`)**: the frozen `likelihood_bound` and `jump_mean` fix `T` before the constant, so they cannot be used with `T = T_N → ∞`.  Needed: `lt_likelihood_bound` (explicit `C(1+e^{AT})`) and `lt_jump_mean` (explicit `e^{β(M + 2Me^{AT})}/N`); the frozen statements are their corollaries.

Quantifier order audit: `κ₀` before `κ`, constants `C, α, N₀` after `κ` and before `ρ`; `long_time_*`: `η, N₁` after `ε`, before `ρ`; all uniform in `ρ` where used.

## 1.3 Chaos block: routes, splits, sizes

File `lean/ChaosProofs.lean` (compiles, 0 errors).  PROVED there: `marginal_tv_common_set_of_plan`, `long_time_tv_of_plan`, `exp_Tlong`, `Tlong_pos`.

| frozen | plan lemmas | new lines | risk |
| --- | --- | --- | --- |
| `marginal_tv_common_set` | `tv_map_conditioned_le` 40, `marginal_tv_general` 35, corollary proved | 75 | `tvDist` as sup over sets [R] |
| `attraction_conclusion_of_common_set` | proved in library | 0 | no |
| `common_event_mass` | `ce_structure` 25, `ce_layer_cake` 30, `ce_arith` 60, assembly (`stopTime_facts`, `LossEstimate`) 60 | 175 | no |
| `jump_mean` | corollary of `lt_jump_mean` 50 (+ `marked_pair` `p = 3/2` from Stop) | 65 | no |
| `likelihood_bound` | corollary of `lt_likelihood_bound` 40 | 50 | no |
| `common_set_entropy` | `kl_on_common_set` 150 (`kl_density`, `kl_variational`, `kl_absorb`), assembly 80 | 230 | `kl_density` [R] (killed-space density), absorption needs finiteness |
| `long_time_entropy` | assembly from `kl_on_common_set`, `lt_likelihood_bound`, `lt_jump_mean`, `ce_*`, `lt_loss_tendsto` | 80 | no |
| `long_time_mass` | `lt_loss_tendsto` 30, assembly 20 | 50 | no |
| `long_time_tv` | proved | 0 | no |

Writer packages: **CH-1** (`tv_map_conditioned_le`, `marginal_tv_general`, `ce_structure`, `ce_layer_cake`, `ce_arith`, `lt_loss_tendsto`; ~280, independent of Stop, needs only Partition `laws_symmetric`/`block_marginal_tv`); **CH-2** (`kl_on_common_set` + `common_set_entropy` assembly; ~380; needs Partition `gibbs_variational`, `sublaw_density`, `flow_likelihood`, CH-1); **CH-3** (`lt_likelihood_bound`, `lt_jump_mean`, `likelihood_bound`, `jump_mean`, `common_event_mass`, `long_time_entropy`, `long_time_mass`; ~360; needs ST-2, ST-5 (`velocity_integration`), ST-0 `marked_pair`, CH-1, CH-2).

## 0.4 Truth check of the Paths block (21 statements read: 21 TRUE, no counterexample; 3 hidden gaps in the routes)

Parse check: `#print Yforce` (with `pp.parens`) gives `q N * Σ_i ‖(q N • Σ_{j≠i} 1_{d ≤ r_ij} ∇G(X_i - X_j)) - ∇U(X_i)‖`: the coefficient of `∇U` is 1, so `forcing_eq_Y0` is consistent (`a_i - E(X_i) = σ(q Σ_{j≠i}∇G - ∇U)`, the `∇W` terms cancel).

* `force_error_mean`, `force_replacement`, `force_variance`: TRUE.  `force_replacement`: replacing `X_i` by `y` changes the term `k = i` by `≤ q(‖row_i‖ + ‖row_i'‖)` and every term `k ≠ i` by `q · q · C(1 + r_{ki}^{-2} 1 + r_{ky}^{-2} 1)`; summing over `k` and using `r_ki = r_ik` gives exactly `C q (1 + A_i + A_i')` with the indicator `r ≥ q` matching `Aforce`; `‖∇G‖ ≤ C(1 + r^{-2})` and `‖∇U‖ ≤ C` by `green_bounds`/`potential_bounds`.  `force_variance` needs `Yforce` bounded and measurable for fixed `N` (so that `evariance` is the genuine variance): `|∇G| ≤ C q^{-2}` on `r ≥ q`.  No junk values: the indicator `1_{r≥q}` removes coincidences (`d = q > 0`); the junk at `d = 0` (`Y_0`) is on a null set only.
* `force_error_transfer`, `force_integral_close`: TRUE.  The statement `¬(Z ∈ 𝒢 → |…| ≤ θTℓ)` equals `Z ∈ 𝒢 ∧ |…| > θTℓ`, so `P(𝒢ᶜ)` is not even needed.  The Bochner integral `∫_0^T Y_0(X(t)) dt` is genuine on `𝒢` (path alive on `[0,T]`, `Y_0` continuous in `t` while positions are distinct), and the integrand is jointly measurable by `flow_measurable`, so Tonelli (`lintegral_lintegral_swap`) applies; `StronglyMeasurable.integral_prod_right` gives measurability of `Z ↦ ∫ Y_0` without integrability.  Quantifier order: `θ` before `κ₀` (as stated; the application `θ = c₁/2` in `paths_sharp` has `c₁` from `force_mean_lower` independent of `κ`, OK).  `κ` must be below the minimum of `κ₀` of `common_event_mass`, `force_integral_close` and `tagged_transfer` in the assemblies.
* `gronwall_comparison`: TRUE with `C` depending on `T` and the Lipschitz constant `B` of `E` only (`equilibrium_regular`, uniform in `ρ`).  Hidden point: the first term of `pathError` is a periodic distance of cell representatives while Gronwall is done on the lifts; periodic distance `≤` lift distance (`geometry_facts` 8, 12), and `E` is periodic on the torus (needs the small plan lemma `E_periodic_lipschitz`, 30 lines, from `TorusGreenSpec.periodic`).  Junk: the `sSup` of the set of phase distances is `≥ 0` always (empty or unbounded gives `0`), which is the only property used in `paths_sharp`.
* `forcing_eq_Y0`: TRUE (see the parse check); needs `t ↦ ‖a_i - E(X_i)‖` continuous on `[0,T]` (alive, distinct) so that `∫ Σ = Σ ∫`.
* `paths_probability`: TRUE, `N₀` after `(C, α)`, before `ρ`; threshold constant and probability constant are made equal by `max` (`pathBad` monotone in `C`).
* `encounter_moments`: TRUE for `0 < b ≤ N^{-1/2}`, all `N ≥ 2` (`b ≤ 1` so `P(r ≤ 2b) ≤ min(1, C b³) ≤ C' b³`; the cutoff `b ≤ N^{-1/2}` is exactly what makes `N b⁴ ≤ b` irrelevant: both variance terms `b + N b⁴` are `≤ 2 N^{-1/2}`).  Disjoint ordered pairs are independent (covariance exactly `0`), the same unordered pair gives `N² b³`, one common endpoint `N³ b⁶`; division by `(N b)²` gives `b + N b⁴`.  Velocities are Gaussian with variance `1/β` so `E|w|² = 6/β`.  `evariance` is the right notion (every term bounded, no junk).
* `tagged_transfer`: TRUE, but the docstring route is misleading (the factor `N^{1/12}` of `transfer_estimate` multiplies the mean part and would give `N^{13/12} b²`).  Correct route: `E[1_𝒢 Y(Z(t))] ≤ E_Q Y + E[1_𝒢 |Y(Z(t)) - E_Q Y|]` (mean subtracted on the TRUE law, `Q(𝒢) ≤ 1`), then `transfer_estimate` on `|Y - E_Q Y|` costs `N^{1/12} √(b + N b⁴) ≤ N^{1/12} N^{-1/4} = N^{-1/6}`: this is `tt_decomp` in the plan.  The `J > 0` branch (`velocity_integration` (2) componentwise, `Q(J>0) ≤ C/N`) is needed because `Y` involves velocities of the jump-prone pairs.
* `tagged_probability`: TRUE for all `N ≥ 2`, all `b > 0`.  For `b > N^{-1/2}`: `N b² > 1` so `C ≥ 1` suffices.  For `b ≤ N^{-1/2}`: initial closeness `≤ N · C b³`, `𝒢ᶜ`, and the crossing event `b ≤ ∫_0^T Σ_j 1_{r_ij ≤ 2b}|w_ij| dt`; by exchangeability `E[1_𝒢 Σ_{j≠i} …] = b E[1_𝒢 Y]` (needs `𝒢` symmetric and the permutation equivariance of `liveFlow`, `Infra/Flow.lean` L60-61), so `P ≤ ∫_0^T E[1_𝒢 Y(Z(t))] dt ≤ T C(N b² + N^{-1/6})`.  No independence of trajectories.
* `min_distance_probability`: TRUE (as in §0.4 summary: `crossing_estimate` at `b = δ q` plus `LossEstimate`; `M = 1 + κ' log⁺(1/(δ+q))`; `α = min(cκ', 1 - Cκ')`; small `N` by enlarging `C`).  `δ ≤ 1` is used (`δ² ≤ δ`).
* `empirical_paths`: TRUE.  Hidden gap: `PathBL` is Lipschitz for `pathDist` (sup of LIFTED Euclidean distances) but `paths` controls the PERIODIC distance.  Resolution (`ep_lift_periodic`): for two continuous lifts with the same start, if the periodic sup distance `D < 1/2` then the lifted difference stays in the ball around the lattice point `0` (continuity), so `pathDist ≤ D`; if `D ≥ 1/2` then `|ΔΦ| ≤ 2 ≤ 4D`.  Hence `|ΔΦ| ≤ max(L, 4) · D`.  Constants `C, α` of `paths` do not depend on `L`, `Φ`, so `N₁` before `ρ, Φ` is legitimate.  Chebyshev: `Φ(refPath Z_i)` iid, `|Φ| ≤ 1`, `P(|·| > ε/2) ≤ 4/(ε² N)`; `AEStronglyMeasurable` hypothesis is exactly what `MemLp 2` needs.
* `no_close_encounters`: TRUE; proved in `PathsProofs.lean` from `min_distance_probability` and `tagged_probability`.
* Motion `translation_conjugates_motion`, `translation_conjugates_flow`, `moving_laws`, `moving_path_invariance`: TRUE.  Checked: trap `∇W(x + a) = ∇W(x) - ä` (`ä = -ω² a`, `∇W = ω² x`), torus `W = 0`; `E(x̄ + a - a) = E(x̄)`; `IsReferenceTrajectory` is a global `HasDerivAt` so the derivative at `t = 0` is genuine.  `moving_path_invariance` uses `distance` depending on `x - y` only (`distance .torus x y = ‖nearRepresentative (x - y)‖`), the wrap invariance (`geometry_facts` 12), and periodicity of `E` to absorb the lattice vector in `wrap(x̄ + a) - a - x̄`; the `liveLift` of the shifted configuration differs from `shiftLift` of the live lift by a lattice vector per particle, invisible to `particleAcceleration` (periodic `green`).  `moving_laws`: `Measure.map` of a non-measurable map is `0`, but `killedFlow` (`flow_measurable`) and `shiftKilled` (measurable equivalence) are measurable, so the three equalities hold; `klDiv` invariance by `klDiv_map_le` applied to the shift and its inverse; `tvDist` likewise; `marginal` commutes with the coordinatewise shift.  `k = 0` is trivial (both marginals are the Dirac mass).
* `force_mean_lower`: TRUE, uniformly in `ρ`: `ρ ≥ c(β, Cρ, g)` on a ball by `equilibrium_regular` + `potential_bounds` (normalisation `Z ≤ ∫ e^{-βW + C}` trap, `≤ e^C` torus); only a.e. statements (`Equilibrium.gibbs` is a.e.) are used, inside a `lintegral`.  `N₀` before `ρ`.
* `force_double_integration`: TRUE (`Lip ≥ 0` is forced by the hypothesis because `Pos` is nontrivial).  `‖a_i - E(X_i)‖ ≤ ‖a_i - E(X̄_i)‖ + Lip‖X_i - X̄_i‖`, `|X - X̄|(t) ≤ t ∫_0^T |V̇ - E(X̄)|` (same start, same initial velocity), `∫_0^T t dt = T²/2`.  On the torus `E(X̄)` is evaluated at the cell representative `.1.val`, `E` periodic (`E_periodic_lipschitz`).
* `paths_sharp`: TRUE.  Chain: `E_Q Y_q ≥ c₁ℓ`; with `θ = c₁/2`, outside an event of probability `C N^{-α}`, `∫Y_0 ≥ T c₁ℓ/2` on `𝒢`; `force_double_integration` with `Lip = B`; `pathError ≥ q Σ_i ∫ ‖a_i - E(X̄_i)‖` because the first term is `≥ 0`; `c := T c₁ /(4(1 + T² B/2))`; the strict `<` in the event is then impossible on `𝒢 ∩ good`.

**Route gaps (no defect in the statements):** (i) `empirical_paths`: the lift versus periodic gap `ep_lift_periodic` above; (ii) `tagged_transfer`: subtract the mean on the true law (`tt_decomp`); (iii) `gronwall_comparison`/`force_double_integration`: periodicity and Lipschitz constant of `E` is not exported by any frozen statement in the needed form, hence the plan lemma `E_periodic_lipschitz` (derived from `equilibrium_regular` and `TorusGreenSpec.periodic`).  `force_variance` needs a stated Efron-Stein inequality (`efron_stein`, 80 lines, not in Mathlib): no frozen statement provides it, the plan has it as the single biggest `[R]` item of the block.

## 1.4 Paths block: routes, splits, sizes

File `lean/PathsProofs.lean` (397 lines, compiles, 23 plan lemmas with `sorry`).  PROVED there: `gronwall_comparison_of_plan` (from `gw_phase_bound`, `gw_second_term`), `force_mean_lower_of_plan` (from `fl_cones`, `fl_exchange`), `no_close_encounters_of_plan` (from `min_distance_probability`, `tagged_probability`, `row_estimate`, `loss_explicit`, `loss_of_explicit`; explicit `δ₀ = min(1, ε₁/2)`, `η = √(ε/(2C₂))`, `N₁ = max ⌈2/ε₁⌉ ⌈(2C₂/ε)^{1/α₂}⌉`).

| frozen | plan lemmas | new lines | risk |
| --- | --- | --- | --- |
| `force_error_mean` | `gradPotential_eq` 50, `yforce_bounded_measurable` 25, `fe_near` 30 (`ball_integral`, `rf_gradient_green`), `fe_far` 45 (conditional variance), assembly 40 | 190 | `gradPotential_eq` [R] (differentiation under the integral) |
| `force_replacement` | deterministic bound; `force_A_moment` 35 for the next step | 60 | no |
| `force_variance` | `efron_stein` 80, `force_A_moment`, assembly 50 | 165 | `efron_stein` [R] (filtration on `Fin N → α`; Mathlib has no Efron-Stein) |
| `force_error_transfer` | `fet_fluct` 35 (`velocity_integration` (1), `l2_bound`, `force_variance`), `fet_near` 45 (`marked_pair`), assembly 40 | 120 | no |
| `force_integral_close` | Tonelli + Markov (`mul_meas_ge_le_lintegral₀`, `lintegral_lintegral_swap`, `StronglyMeasurable.integral_prod_right`), `Ico_ae_eq_Icc` | 80 | joint measurability via `flow_measurable` [R] |
| `gronwall_comparison` | `E_periodic_lipschitz` 30, `gw_phase_bound` 70 (`norm_le_gronwallBound_of_norm_deriv_right_le`), `gw_second_term` 25, assembly PROVED | 125 | `gw_phase_bound` [R] (lifts) |
| `forcing_eq_Y0` | `fy_pointwise` 45, assembly (`integral_finset_sum`) 30 | 75 | no |
| `paths_probability` | assembly from `gronwall_comparison`, `forcing_eq_Y0`, `force_integral_close` (`θ = 1`), `force_error_mean`, `common_event_mass` | 70 | no |
| `empirical_paths` | `ep_lift_periodic` 50, `ep_chebyshev` 35 (`meas_ge_le_variance_div_sq`, `IndepFun.variance_sum`, `iIndepFun_pi`), assembly 40 | 125 | `ep_lift_periodic` [R] |
| `no_close_encounters` | proved | 0 | no |
| `min_distance_probability` | `md_cover` 20 (`stopTime_facts`), `md_arith` 50, assembly (`crossing_estimate`, `LossEstimate`) 70 | 140 | no |
| `encounter_moments` | `em_mean` 40, `em_cov_zero` 25, `em_var_same` 40, `em_var_shared` 60, assembly 40 | 205 | `em_var_shared` [R] (conditioning on the common endpoint) |
| `tagged_transfer` | `tt_decomp` 40, `tt_J0` 60 (`transfer_estimate`, `l2_bound`, `encounter_moments`), `tt_Jpos` 60 (`velocity_integration` (2), `marked_bound` `p = 1`), assembly 30 | 190 | `tt_Jpos` [R] |
| `tagged_probability` | `tp_exchange` 30 (`pi_map_perm` of Part A, `laws_symmetric`, flow equivariance), `tp_crossing` 40, assembly 70 (`common_event_mass`, `tagged_transfer`) | 140 | no |
| `translation_conjugates_motion` | chain rule on `shiftLift`; `E_periodic_lipschitz` | 60 | no |
| `translation_conjugates_flow` | uniqueness of maximal trajectories (`local_particle_flow`), lattice vectors per particle | 120 | [R] (maximal trajectory bookkeeping, `sSup` lifetime) |
| `moving_laws` | `shiftKilled` measurable equivalence (`MeasurableEquiv`, wrap measure preserving), `klDiv_map_le` twice, `tvDist` of images | 80 | no |
| `moving_path_invariance` | `translation_conjugates_flow`, `E_periodic_lipschitz`, invariance of `distance` and `phaseDistance` | 70 | no |
| `force_mean_lower` | `fl_annulus` 60 (binomial/annulus mass), `fl_cones` 60, `fl_exchange` 35; assembly PROVED | 155 | `fl_annulus`, `fl_cones` [R] (cone geometry, torus correction) |
| `force_double_integration` | deterministic (same as `gw_second_term`, double integration of a `C¹` curve) | 60 | no |
| `paths_sharp` | assembly (`force_mean_lower`, `force_integral_close`, `force_double_integration`, `gronwall_comparison`) | 70 | no |

Writer packages (about 300-400 lines each; `PT-n` may import the frozen statements of Stop and Chaos, which are given):
* **PT-1 (force I)**: `E_periodic_lipschitz`, `gradPotential_eq`, `yforce_bounded_measurable`, `fe_near`, `fe_far`, `force_error_mean`, `force_replacement`, `force_A_moment` (about 345; needs `ball_integral` from ST-0).
* **PT-2 (force II)**: `efron_stein`, `force_variance`, `fet_fluct`, `fet_near`, `force_error_transfer`, `force_integral_close` (about 380; needs PT-1 lemmas `force_A_moment`, `yforce_bounded_measurable`, Chaos `common_event_mass` and Stop `velocity_integration`, `l2_bound`, `marked_bound` as given statements).
* **PT-3 (comparison, empirical)**: `gw_phase_bound`, `gw_second_term`, `fy_pointwise`, `forcing_eq_Y0`, `paths_probability`, `ep_lift_periodic`, `ep_chebyshev`, `empirical_paths` (about 395; needs PT-1 `E_periodic_lipschitz`).
* **PT-4a (close encounters)**: `md_cover`, `md_arith`, `min_distance_probability`, `em_*`, `encounter_moments` (about 345; independent).
* **PT-4b (tagged)**: `tt_decomp`, `tt_J0`, `tt_Jpos`, `tagged_transfer`, `tp_exchange`, `tp_crossing`, `tagged_probability` (about 330; needs PT-4a `encounter_moments` as the given statement).
* **PT-5 (motion)**: four Motion statements (about 330; needs `E_periodic_lipschitz` from PT-1, Infra Flow `local_particle_flow`).
* **PT-6 (sharp)**: `fl_annulus`, `fl_cones`, `fl_exchange`, `force_mean_lower`, `force_double_integration`, `paths_sharp` (about 285; needs `yforce_bounded_measurable` from PT-1).

## 0.5 Truth check of the Final block (4 statements: 4 TRUE)

* `attraction`, `repulsive_entropy`, `paths` (`Setting/Law.lean`): their statements are the types of `attraction_of_lemmas`, `repulsive_entropy_of_lemmas`, `paths_of_lemmas` (`Final/Assembly.lean`, already proved from the E2b statements); `FinalProofs.lean` checks this by `type_of%` (`attraction_from_lemmas` etc., compiled).  Hence no further truth check beyond that of the lemmas used; quantifier order: `attraction` has `N₀` before `ρ` (from `common_set_entropy`); `repulsive_entropy` is uniform in `ρ` with `C` before `ρ`; `paths` has `N₀` only in the first clause and `N ≥ 2` in the other two, which is exactly the content of the merging step in `paths_of_lemmas` (min of exponents, `(3/2)^{α'}` factor).  The `paths` clause 1 needs `N₀` (= `max N1 2`), clauses 2, 3 hold for all `N ≥ 2` (small `N` absorbed in `C`: `min_distance_probability`, `tagged_probability` are all-`N`).
* `attractive_gibbs_diverges`: TRUE for all `N ≥ 2`, `β > 0`, both geometries.  Edge cases: the integral is a `lintegral` in `ℝ≥0∞`, so divergence is `⊤` (no Bochner junk).  Pair weight `exp(β q G(x_1 - x_2))` with `G ≥ 1/(2 d)` near the diagonal (trap `G = 1/r`, torus `TorusGreenSpec.singular`), `exp u ≥ u³/6` gives `≥ c d^{-3}`, whose integral over a ball in `ℝ³` diverges logarithmically.  All other factors are bounded below on a fixed positive-measure region: `green ≥ -C` (`green_bounds`), `W ≥ 0`, Gaussian velocity factor `> 0`; in the trap the other positions stay in a compact set.

## 1.5 Final block: routes and sizes

File `lean/FinalProofs.lean` (87 lines, compiles).  PROVED: `attraction_from_lemmas`, `repulsive_entropy_from_lemmas`, `paths_from_lemmas` (agreement of the frozen headline with the assembly), `attractive_gibbs_diverges_of_plan` (from `gd_region`; 25 lines of measure theory: `setLIntegral_mono'`, `setLIntegral_le_lintegral`, `lintegral_const_mul'`, `ENNReal.mul_eq_top`).  Plan lemmas: `gd_radial_divergence` 45 (dyadic annuli, `Measure.addHaar_ball`, `ENNReal.tsum_const_eq_top_of_ne_zero`; no lintegral polar formula in Mathlib, `integral_fun_norm_addHaar` is Bochner), `gd_weight_lower` 35, `gd_region` 100 [R] (product/region bookkeeping, `lintegral_prod`, change of variables `(x_1, x_2) ↦ (x_1 - x_2, x_2)`, torus versus trap).  **Package FN-1** (about 200 lines, independent of everything else).  Pitfall found: `Z ⟨0, by omega⟩` inside a `calc` makes the elaborator time out (`whnf`); state the lemma with explicit indices `i j : Fin N` and instantiate once.

## 3. Global dependency order and tiers (max 4 writers in parallel)

Dependencies between packages are only through SHARED HELPER LEMMAS, not through frozen statements: a proof file may import every statement file before it in the import chain (`Partition < Stop < Chaos < Paths < Final`), so e.g. PT-2 uses `velocity_integration`, `l2_bound`, `common_event_mass` as given.  Helper lemmas that must be exported by a package are: ST-0 (`ball_integral`, `marked_pair`, `exit_markov`, `chernoff_abs`, `tw_*`), PA-1 (`bg_eq_smooth_add_short`, `fm_kernelData_short`), CH-1 (`marginal_tv_general`), PT-1 (`E_periodic_lipschitz`, `yforce_bounded_measurable`, `force_A_moment`).

Partition packages (from §1): **PA-1** `markedLaw_facts`, `fixed_marks_partition`, `hKernel_data` (about 350); **PA-2** `split_kernel` (355); **PA-3** `jKernel_potential`, `split_decomposition`, `repel_energy_bound` (about 265); **PA-4** `repel_entropy_identity` (290); **PA-5** `repel_kl_bound` (160, can be merged with PA-3).  Stop: ST-0..ST-8 (§1.2b).  Chaos: CH-1..CH-3 (§1.3).  Paths: PT-1..PT-6 (§1.4).  Final: FN-1.

| wave | writers (4 at a time) | note |
| --- | --- | --- |
| 1 | ST-0, ST-1, ST-3, PA-1 | ST-0 first (helpers); ST-3 and ST-1 independent |
| 2 | ST-2, ST-4, PA-2, FN-1 | ST-2 `initial_failure` part waits for ST-1 |
| 3 | ST-5, CH-1, PA-3, PT-1 | |
| 4 | ST-6, ST-7, PA-4, PT-2 | |
| 5 | ST-8, CH-2, PT-3, PT-5 | CH-2 needs CH-1 |
| 6 | CH-3, PT-4a, PT-4b, PT-6 | CH-3 needs ST-2, ST-5, CH-1, CH-2 |
| 7 | PA-5 | small; may be moved into any earlier wave with a free slot |

Critical path: ST-0 -> ST-4 -> ST-5 -> ST-6/ST-7 -> ST-8 (five sequential packages, about 1750 lines).  Total volume: Partition about 1700 new lines, Stop about 3100, Chaos about 1020, Paths about 2800, Final about 200; about 8800 lines in 25 packages.

Quantifier-order audit across the blocks (what later statements need): (1) `LossEstimate`/`RowEstimate` constants come from `row_estimate` and `loss_explicit` BEFORE `T`, `κ`; (2) `κ₀` is a minimum over the `κ₀` of `common_event_mass`, `force_integral_close`/`force_error_transfer`, `tagged_transfer`; the three Paths assemblies must take this minimum explicitly; (3) all `N₀` precede `∀ ρ` (uniformity in `ρ`) except where the frozen statement says otherwise: `lowEnergy_work` was the single violation and was fixed; (4) `θ` precedes `κ₀` in `force_integral_close` (legitimate, `θ = c₁/2` is independent of `κ`); (5) `empirical_paths`: `N₁` precedes `Φ` and `ρ`, `C, α` of `paths` do not depend on `L`.

## 4. Reusable items

* **Part A (import, namespace `CoulombCutoff`)**: `klDiv_marginal_mul_le` (Superadditivity.lean), `tvDist_le_sqrt_klDiv` (Pinsker.lean), `klDiv_withDensity_eq_integral_log` (Entropy), `pi_map_perm` (Entropy.lean: exchangeability, used in `laws_symmetric`, `tp_exchange`, `fl_exchange`), `measure_exceptional_times_le` (FubiniMarkov.lean: Markov in `t`, `force_integral_close`), `hoeffding_sum`, `hoeffding_sum_abs` (Infra/Fluct/Hoeffding.lean: rows, `chernoff_abs`), `bernstein_signed_vector` (Infra/Probability/Bernstein.lean: `lg_row`), `integral_rpow_norm_ball` (Infra/Potential/LocalIntegrability.lean: `ball_integral`, stated on `CoulombCutoff.Pos`, copy, and `fe_near`, `fe_far`), `hamFlow_measurePreserving` (Flow/Liouville.lean), `map_withDensity_of_measurePreserving` (Flow/Density.lean), `dist_le_of_solutions_Icc` (VP/Characteristics.lean: pattern for `gw_phase_bound`).  Part A needs explicit imports (they are not transitively imported); the coordinator adds them to the frozen statement files that name them.
* **Part C (copy only)**: `Infra/Entropy/Gibbs.gibbs_le` (pattern for `gibbs_variational_proof`; already reproved in `PartitionProofs.lean`).
* **Part D (copy only)**: none of the Paths/Final lemmas has a counterpart; `ExampleSplit.lean` style (split + assembly) only.
* **Proved in the plan files (copy the body)**: `exit_markov`, `chernoff_abs`, `tw_mono/tw_scale/tw_ge`, `loss_explicit_of_plan`, `row_estimate_of_plan` (StopProofs); `marginal_tv_common_set_of_plan`, `long_time_tv_of_plan`, `exp_Tlong` (ChaosProofs); the Partition assemblies listed in §1; `gronwall_comparison_of_plan`, `force_mean_lower_of_plan`, `no_close_encounters_of_plan` (PathsProofs); `attractive_gibbs_diverges_of_plan` (FinalProofs).
* **Mathlib names `#check`ed in this plan**: `mul_meas_ge_le_lintegral₀`, `lintegral_lintegral_swap`, `Measurable.lintegral_prod_left'`, `setLIntegral_congr`, `Ico_ae_eq_Icc`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`, `measurePreserving_arrowProdEquivProdArrow`, `lintegral_mono_set`, `measure_union_le`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `ProbabilityTheory.mgf_gaussianReal`, `ConvexOn.map_sum_le`, `meas_ge_le_lintegral_div`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `iIndepFun_pi`, `meas_ge_le_variance_div_sq`, `IndepFun.variance_sum`, `variance_le_expectation_sq`, `klDiv_map_le`, `norm_le_gronwallBound_of_norm_deriv_right_le`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `StronglyMeasurable.integral_prod_right`, `Measure.addHaar_ball`, `Measure.pi_map_piCongrLeft`, `setLIntegral_le_lintegral`.  Not in Mathlib: Efron-Stein, a `lintegral` polar-coordinates formula.
