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
