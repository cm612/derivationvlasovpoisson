# Status of Part C

| Node | Content | Files | State |
|---|---|---|---|
| U5, U6 (entropy tools) | Gibbs inequality, `eq:transfer`, Donsker-Varadhan, lower semicontinuity, exponential density | `Infra/Entropy/` | PROVED, standard axioms |
| C3 (noise) | existence of Wiener measure (`exists_isWienerMeasure`) | `Infra/Wiener/`, `Setting/NoiseExists.lean` | PROVED, standard axioms |
| G0 | statement of the main theorem and of the secondary claims | `Setting/` | FROZEN 2026-12-23 (read against the paper by the orchestrator) |
| G1 (particle equation) | local existence, uniqueness, exit from compacts, one-particle path (existence, uniqueness, Lipschitz dependence, measurability) ; the path map is a.e. measurable (`pathMap_aemeasurable`, by the regularised system), so `particleLaw` is a genuine image law | `Infra/ODE/` | PROVED, standard axioms; no `sorry` left in the package |
| C4 (exponential moment) | `exp_moment_bound` (L840-905 at fixed assignment): PROVED, standard axioms. Still to do: random partition, `eq:thin` | `Infra/Matching/` | PROVED |
| Dynkin D0-D3, D5 | probability space, filtration, independent Gaussian increments, second-order Taylor formula | `Infra/Dynkin/{Space,Moments,Taylor}.lean` | PROVED, standard axioms |
| Dynkin D6, D7, D8a, D8b | hitting times are stopping times, stopped systems, exact mean of the step polynomial, decomposition of the step remainder | `Infra/Dynkin/{Hitting,System,StepAlg,Step}.lean` | PROVED, standard axioms |
| Dynkin D8c-D8e | the sums of Taylor remainders, of Riemann errors and of the steps containing the stopping time tend to `0` | `Infra/Dynkin/{Remainder,Straddle}.lean` | PROVED, standard axioms |
| Dynkin D11 | regularised particle system as a process; equal to the singular solution while particles are separated; stopped version for the Dynkin formula. `forceKt` is `forceReg` of the plan; `ν` finite; `0 < ρ` in `regProcess_eq_solOf` | `Infra/Dynkin/Glue.lean` | PROVED, standard axioms |
| Girsanov G1-G5 | Gaussian shift, progressive measurability, window averages, interpolated noise, lower semicontinuity of the entropy when both laws move | `Infra/Girsanov/{Gauss,Prog,Freeze,Interp}.lean`, `Infra/Entropy/LowerSemicontinuity.lean` | PROVED, standard axioms |
| Girsanov G6 | discrete change of measure on a mesh: density `e^{-Λ}`, law of the shifted steps, entropy `≤ ½ E ∑ h|δ|²` | `Infra/Girsanov/Mesh.lean` | PROVED, standard axioms |
| Girsanov G7, G8 | entropy of the mesh comparison paths, convergence in probability of paths and reference laws, convergence of energies | `Infra/Girsanov/{Paths,Limit}.lean` | PROVED, standard axioms |
| Girsanov G9, G11 | `girsanov_klDiv`: entropy of the comparison paths `≤ ½ E∫∑|δ_i|²` (`T ≠ 0`); `compPaths_eq_of_sol`: they agree with the true particles up to `τ_i` | `Infra/Girsanov/Main.lean` | PROVED, standard axioms |
| Girsanov G10 | `girsanov_klDiv_entropy`: general initial law, entropy `≤ H(μ | f^{⊗N}) + ½ E∫∑|δ_i|²` | `Infra/Girsanov/Entropy.lean` | PROVED, standard axioms: the Girsanov block is complete |
| Dynkin D4 | Brownian maximal bound (`wiener_osc_tail_uniform`, `wiener_osc_moment`) | `Infra/Wiener/MaxBound.lean` | PROVED, standard axioms |
| `prop:weights`, `eq:dual` | hierarchy before the first exit | plan `harness/blueprint/HIERARCHY.md` | planned, corrections being entered |
| A1 (`lem:angular`) | incoming test function, relative variables | `Stops/Angular*` | profile, generator formula, exact cancellation, pointwise bounds of `Φ`, `(𝒟Φ)_+`, `∇_u Φ` (`angBounds_pointwise`) PROVED, standard axioms; the bound of `∇_u Φ` has `r^{-7/8}` in place of the paper's `r^{-1/2}`, which is enough for the integral; one lemma raises `maxHeartbeats` locally; norm integral and `angular_holds : AngularStatement` PROVED, standard axioms |
| Limit equation, group K | `K` Borel, periodic, `|K| ≲ d^{-2}`, `|DK| ≲ d^{-3}`, exact near integral over the cell, both geometries | `Limit/Kernel.lean` | PROVED, standard axioms |
| Limit equation, group N and singular Gronwall | norms of `B`, `‖ρ‖_{1,p} ≲ ‖h‖_B`, `K ∗ ρ` bounded and continuous, near part `≲ r^{1-3/p}`, canonical field, size of the data in `B` | `Limit/{Norms,Field,Gronwall}.lean` | PROVED, standard axioms |
| Limit equation, group G (kernel) | the explicit kinetic Gaussian kernel: positivity, mass one, factorisation, weighted moments uniform in `τ ≤ 1` | `Limit/Gauss.lean` | PROVED, standard axioms |
| Limit equation, G3, G4 | the operators `S_τ`, `S_τ∇_v·`; the shear preserves volume, also over the periodic cell; `‖T_κ h‖_B ≤ 4 ∫|κ|⟨b⟩⁴ ‖h‖_B` (by weighted Jensen) | `Limit/{Shear,KernelLemma}.lean` | PROVED, standard axioms |
| Limit equation, G0, G5 (first half) | Minkowski integral inequality (`μ` σ-finite); `‖S_τ h‖_B ≲ ‖h‖_B`, `‖S_τ∇_v·g‖_B ≲ τ^{-1/2}‖g‖_B` | `Limit/{Minkowski,Estimates}.lean` | PROVED, standard axioms |
| Limit equation, G5 | `S_estimates`: also `‖S_τh(·+ξ) - S_τh‖_B ≲ |ξ| τ^{-3/2}‖h‖_B` and the same with `∇_v·` and `τ^{-2}` | `Limit/Translate.lean` | PROVED, standard axioms |
| Limit equation, G6, G7, groups D, M, P, R, F | plan `harness/blueprint/LIMIT.md` | `Limit/` | G in progress |
| Hierarchy E1 | `pow_increment_le`: chain inequality for `a^p ϖ` when `a` has downward jumps | `Hierarchy/PowIncrement.lean` | PROVED, standard axioms |
| End of Part C | comparison, centred force, transfer, forward equation, occupation: plans `harness/blueprint/{ENDGAME,FORWARD}.md`, reviewed and corrected | | to be proved |
| Hierarchy E2, first part | mollifiers, `L¹` commutator bound uniform in `δ`, commutator identity for divergence-free fields | `Hierarchy/Mollify.lean` | PROVED, standard axioms; the limit `δ → 0` and `energy_inequality` remain |
| Hierarchy W1 | definitions of scales, weights, energies, fluxes; `weight_bracket_bound`: the bracket of `eq:test` is `≤ C_b k` (both geometries, both signs) | `Hierarchy/{Defs,Weight}.lean` | PROVED, standard axioms |
| Hierarchy F1, geometry | cost of an added particle: `H_{k+1} - H_k ≥ |u|² - C_A - 2cL 1_U(y)` for attraction, `≥ |u|² - C` for repulsion | `Hierarchy/FluxGeom.lean` | PROVED, standard axioms; kernel integral and Hölder step remain |
| Hierarchy E2, limits | mollifications converge in `L¹` and `L²`; the commutator tends to `0` in `L¹` (Lipschitz divergence-free field, `g ∈ L¹`) | `Hierarchy/MollifyLim.lean` | PROVED, standard axioms |
| Dynkin D9 | `dynkin_killed`: stopped and killed Dynkin formula for `C³_b` functions, `E[G(e^{-A_t}ψ(Z_t) - e^{-A_s}ψ(Z_s))] = E[G∫_s^t 1_{u<ζ} e^{-A_u}(𝒢ψ - cψ)du]`, `ν` finite, `σ ≥ 0` | `Infra/Dynkin/{GenK,Formula*}.lean` | PROVED, standard axioms |
| Dynkin D10 | surviving mass inequality, `dynkin_marginal` (weak form of `eq:marginal` for the first `k` particles), exponential clock | `Infra/Dynkin/Surviving.lean` | PROVED, standard axioms |
| Hierarchy F1 (kernel) | uniform bound of the kernel integral over the added particle, weighted Hölder inequality (exponents 256, 256/255), lower bound of the energy increment | `Hierarchy/FluxKernel.lean` | PROVED, standard axioms |
| Hierarchy S1, S2 | good configurations form an open set, initial discard is closed, `eq:row` (`row_bound`) | `Hierarchy/Scales.lean` | PROVED, standard axioms |
| Hierarchy F1 | flux estimate `eq:flux` (`flux_bound`), p = 256, both signs, both geometries | `Hierarchy/Flux.lean` | PROVED, standard axioms |
| Hierarchy E2 (fixed time) | static energy inequality `energy_static` (integration by parts, Young), `p ≥ 3`; divergence-free transport field | `Hierarchy/EnergyStatic.lean` | PROVED, standard axioms; `EnergyMoll`, `Energy` to do |
| Hierarchy E2 (plan) | mollified energy inequality and passage to the limit, statements checked with Lean | `harness/blueprint/ENERGY.md` | plan |
| Hierarchy G1, G2 | logistic bound, integral Gronwall lemma, descending comparison in `k` | `Hierarchy/Comparison.lean` | PROVED, standard axioms |
| Limit G6 | semigroup law `S_{a+b} = S_a S_b` on integrable functions | `Limit/Semigroup.lean` | PROVED, standard axioms (no longer used after the simplification in LIMIT.md, section 6) |
| Limit D (plan) | simplified plan without norm continuity in time, statements checked with Lean | `harness/blueprint/LIMIT.md` section 6 | plan |
| HIERARCHY G2, D1, P3 | `Ynorm_mono`, `Ynorm_iSup_le`, `dual_estimate` (with `SFinite` measures: correction of the blueprint) | `Hierarchy/YnormLemmas.lean` | PROVED, standard axioms |
| HIERARCHY B1 | the regularised flow is antilipschitz in the start point; volumes of preimages, uniformly in the noise and in `t ≤ T` | `Infra/ODE/Antilip.lean` | PROVED, standard axioms |
| HIERARCHY S3-S5 | the stop `ζ_1` (stopping time), the clock rate, the laws `nuH`, `muK`, and the first `k` particles as a stopped system; `ζ_1 = 0` also if `|B_0| > 1` (null event) | `Hierarchy/Stop.lean` | PROVED, standard axioms; `frame_shift` separate |
| HIERARCHY S5 | `frame_shift`: the process of the transformed data is the shifted process (added hypothesis `RegKernel`) | `Hierarchy/FrameShift.lean` | PROVED, standard axioms |
| HIERARCHY E2 (1) | `Fdel_eq`: the mollified weak inequality as an explicit expression with the commutator; uniform bounds and measurability | `Hierarchy/EnergyMollId.lean` | PROVED, standard axioms |
| FORWARD F0 | definitions of the regularised flow, reversed noise, killed semigroup (dot W1) | `Forward/Defs.lean` | done |
| ENDGAME E5 (part) | `gronwall_source`, `exponents` (dot W2) | `Endgame/Arith.lean` | PROVED, standard axioms |
| ENDGAME E4 (part) | `deleted_columns` (dot W2) | `Endgame/Columns.lean` | PROVED, standard axioms |
| HIERARCHY D2 (top) | `hier_weak_ineq_top` (weak inequality for `k = N`; added `2 ≤ N`, `0 ≤ M`) | `Hierarchy/WeakTop.lean` | PROVED, standard axioms |
| Limit D1 | the Duhamel map: measurability, periodicity, `duhamel_estimate` and the bounds for differences of solutions | `Limit/Duhamel.lean` | PROVED, standard axioms |
| FORWARD F-C | `wiener_rev`: time reversal preserves the Wiener measure (dot W1) | `Forward/WienerRev.lean` | PROVED, standard axioms |
| ENDGAME E4 (part) | definitions of the centred force and of the thinning; `force_decomposition` with `0 < D`, `0 ≤ b` and the column bound as a hypothesis. **Debt:** `K` odd off the periods on the torus, needed for the column bound (dot W2) | `Endgame/DefsForce.lean`, `Endgame/Columns.lean` | PROVED, standard axioms |
| ENDGAME E6 (part) | `transfer_small`, `particle_klDiv_le`, `particleLaw_symmetric`, `block_variance` (dot W2) | `Endgame/Transfer.lean` | PROVED, standard axioms |
| HIERARCHY D2 (exchange) | relabelling: `Zr_permS_ae`, invariance of `ζ_1` and of the clock, `integral_exch_swap`, `integral_muK_succ_eq` | `Hierarchy/Exchange.lean` | PROVED, standard axioms |
| HIERARCHY B2 | `isRegProcess_eq_regSol`, `muK_density` (bounded density with compact support, uniformly in `t ≤ T`), `muK_measurable_coe`; added `IsWienerMeasure W`, `0 ≤ Cs`, s-finite `ν` | `Hierarchy/Density.lean` | PROVED, standard axioms |
| ENDGAME E-N (part) | occupation test function `occPsi`, `OccStar` (statement), sign, support and smoothness; **open:** the three weighted bounds and `occStar_holds` (dot W2) | `Occupation/Profile.lean` | PROVED, standard axioms |
| LIMIT D3 | `linear_exists_unique`: the linear Duhamel equation with a bounded field has a unique solution bounded in `B` (uniqueness without continuity in time, so in a larger class than in the paper) | `Limit/Linear.lean` | PROVED, standard axioms |
| HIERARCHY D1 | `muK_zero_le`, `nuH_exchangeable`, `nuH_frame_relabel` (frame centred at any label) | `Hierarchy/InitMarg.lean` | PROVED, standard axioms |
| FORWARD F-I | `weak_timedep`: weak forward equation for time-dependent tests (dot W1) | `Forward/WeakTime.lean` | PROVED, standard axioms |
| HIERARCHY D2 (`k < N`) | `hier_weak_ineq`: weak form of the hierarchy for `k < N`, with `2 ≤ N`, `0 ≤ M` | `Hierarchy/WeakHier.lean` | PROVED, standard axioms |
| HIERARCHY I1 (part) | pair energy and weight at time `0` on the retained set, whole space | `Hierarchy/InitialY.lean` | PROVED, standard axioms |
| LIMIT D4, D5 | `nonlinear_exists` (time depending only on the interaction and the size of the data), `nonlinear_unique_B` | `Limit/Nonlinear.lean` | PROVED, standard axioms |
| HIERARCHY E2 | `energy_moll`: energy inequality for the mollified density (local `maxHeartbeats 4000000` for one lemma) | `Hierarchy/EnergyMollAux.lean`, `Hierarchy/EnergyMoll.lean` | PROVED, standard axioms |
| HIERARCHY I1 (part) | `Ynorm_le_of_le_smul`, `pi_map_castLE`, `initMarg_le`, `theta_law_le`: density of the initial marginals `≤ S^k`, `S` independent of `N, k, ρ_0` | `Hierarchy/InitialDens.lean` | PROVED, standard axioms |
| ENDGAME E-F | `iid_Q_bound`, `Vfun_bounded` (dot W2; local `maxHeartbeats 900000` for one lemma) | `Endgame/IidQ.lean` | PROVED, standard axioms |
| LIMIT R1 | `translation_bound`: `‖h_t(·+ξ) - h_t‖_B ≤ C|ξ| t^{-3/2}` | `Limit/TransBound.lean` | PROVED, standard axioms |
| FORWARD F-G | `mollify_backward` (dot W1) | `Forward/Mollify.lean` | PROVED, standard axioms |
| HIERARCHY I1 | `initial_Y_bound`: `Y_k(0) ≤ C_in^k`, `C_in` independent of `N, k, ρ_0, A, M` and of `λ_0` (shorter proof than the paper: interpolation between a density bound and an exponential moment) | `Hierarchy/InitialBound.lean` | PROVED, standard axioms |
| FORWARD item 5 (F1, F2) | `exists_cutoff`, `Pk_props`: the killed particle semigroup and the cutoff on configurations (dot W1) | `Forward/Semigroup.lean` | PROVED, standard axioms |
| LIMIT G7 (first half), pairings | `Pfree_gradv_bound`, `Sfree_pairing`, `SdivV_pairing`, `Pfree_time_continuous`: the dual free semigroup | `Limit/Dual.lean` | PROVED, standard axioms |
| FORWARD item 6 | `Phi_measurePreserving`, `Phi_reverse`, `Phi_cell_invariant`: volume, path reversal, unfolding of the torus (dot W1) | `Forward/{Liouville,Unfold}.lean` | PROVED, standard axioms |
| HIERARCHY E2 | `energy_inequality`: the weighted `L^256` inequality for weak subsolutions with a transport term, killing and a flux (mollification, then limit) | `Hierarchy/Energy.lean` | PROVED, standard axioms |
| Setting | `g_neg`, `K_neg`: `g` even, `K` odd off the periods for every `Interaction` (torus: `div(u∇u)` on the cell) | `Setting/Oddness.lean` | PROVED, standard axioms |
| FORWARD item 7 (F7, F8) | `Pk_small_off`, `Phi_eq_solAt`, definition `solAt` (dot W1) | `Forward/SmallOff.lean` | PROVED, standard axioms |
| ENDGAME `eq:thin` | `thin_inequality`, `thin_exp_bound` (dot W2) | `Endgame/Thin.lean` | PROVED, standard axioms |
| ENDGAME E8 (part) | `occ_value_star_bound`: first of the three weighted bounds of `OccStar` (dot W2) | `Occupation/ValueBound.lean` | PROVED, standard axioms |
| LIMIT R2 | `lip_bound`: `‖E_t(x) − E_t(y)‖ ≤ C t^{-9/512}‖x − y‖` (paper `eq:lip`) | `Limit/LipBound.lean` | PROVED, standard axioms |
| FORWARD F3 | `duality` (killed semigroup, periodic killing rate) | `Forward/Duality.lean` (dot W1) | PROVED, standard axioms |
| ENDGAME H | `force_decomposition'` (column hypothesis removed by `K_neg`) | `Endgame/Columns.lean` (dot W2) | PROVED, standard axioms |
| LIMIT (section 6) | `duhamel_weak_continuous`, `field_continuous` | `Limit/WeakCont.lean` | PROVED, standard axioms |
| HIERARCHY P1 (file 3) | `muK_ae_good`, `exists_joint_density`, `Jreg` and its properties | `Hierarchy/JointDensity.lean` | PROVED, standard axioms |
| FORWARD F4 | `Pk_weak` (weak equation of the killed semigroup, signed bounded rate) | `Forward/PkWeak.lean` (dot W1) | PROVED, standard axioms |
| OCCUPATION | `occ_gradient_star_bound` (second bound of `OccStar`) | `Occupation/GradientBound.lean` (dot W2) | PROVED, standard axioms |
| HIERARCHY P1 (file 2) | `exists_regPot`, `wReg`, `wReg_bracket_le` (regularised weight and its differential inequality) | `Hierarchy/WeightReg.lean` | PROVED, standard axioms |
| STOPS S0 | exit data, bad sets, masses; measurability and finiteness | `Stops/Defs.lean` | DEFINED (verbatim from the blueprint), lemmas PROVED |
| LIMIT M0 | `IsLinSol`, `IsProbSolution.toLin`, `narrow_kernel` | `Limit/LinSol.lean` | PROVED, standard axioms |
| FORWARD F9–F11, E7 | `forward_dominate`: a weak forward solution dominates the law of the surviving system. **Group complete** | `Forward/{SurvDefs,Dominate}.lean` (dot W1) | PROVED, standard axioms |
| OCCUPATION | `occ_generator_star_bound`, `occStar_holds` (all three weighted bounds) | `Occupation/GeneratorBound.lean` (dot W2) | PROVED, standard axioms |
| SETTING, non-vacuity | `exists_torus_interaction`: the periodic Coulomb interaction exists for both signs | `Infra/Torus/*.lean` (dot W2) | PROVED, standard axioms |
| HIERARCHY, `eq:Yineq` | `Yr`, `Ynorm_muK_bdd`, `Y_ineq` | `Hierarchy/YIneq.lean` | PROVED, standard axioms (local maxHeartbeats: 1000000 three times, 4000000 for `Y_ineq`) |
| HIERARCHY, `prop:weights` | `prop_weights`: `Y_k(t) ≤ C_0^k` on `[0,T]`, `C_0` before `A, M`, `T` before `N`. **Group HIERARCHY complete.** Stronger than the blueprint: no `A_0 < A`, and also `2 ≤ N_0`, `T ≤ log 2/κ` | `Hierarchy/PropWeights.lean` | PROVED, standard axioms |
| STOPS Q, R | `exit_decomposition`, `clock_mass_eq`, `clock_pair_reduction`, `mu_supported`, `E_eq_mu`, `good_iff_not_bad`; `dual_relabel` (`eq:dual` for any labels), `dual_free_bound` | `Stops/{Reductions,RelabelAlg,Relabel}.lean` | PROVED, standard axioms |
| LIMIT, backward equation | `Pfree_backward_full` (equation, derivatives, joint continuity down to `τ = 0`), `Pfree_backward` | `Limit/Backward.lean` | PROVED, standard axioms (one local maxHeartbeats 1000000) |
| LIMIT, group P | `margAt`, `onePath_marginals_weak`: the law of one particle solves the linear weak equation | `Limit/Marginals.lean` | PROVED, standard axioms |
| STOPS P | `g_lower_bound`, `potential_separated` (`potential_on_Aset`: statement corrected to `2 ≤ N`, open) | `Stops/Potential.lean` (dot W2) | PROVED, standard axioms |
| STOPS M | `Qf_move`, `ordered_sum_lower`, `rd_move`, `exitQ_mesh`, `exitM_mesh`, `noise_event`, `exitV_mesh` | `Stops/Mesh.lean` (dot W1) | PROVED, standard axioms |
| LIMIT M1 (dual) | `dual_h_borel` | `Limit/ProbIsBDual.lean` | PROVED, standard axioms |
| STOPS E | `energy_exit_prob`, `repulsion_no_explosion` | `Stops/Repulsion.lean` (dot W1) | PROVED, standard axioms |
| STOPS P (end) | `potential_on_Aset` | `Stops/Potential.lean` (dot W2) | PROVED, standard axioms |
| STOPS I | `initial_discard`, `initial_speed`, `initial_matching` | `Stops/Initial.lean` (dot W2) | PROVED, standard axioms |
| STOPS T2, T3 | `zetaFull`, `totalExit_eq`, `z1_le_lifetime`, `lifetime_theta` | `Stops/Lifetime.lean` (dot W1) | PROVED, standard axioms |
| STOPS X (part) | common tools; `exit_clock` (total exponent -1457/5120) | `Stops/ExitTools.lean`, `Stops/ExitClock.lean` | PROVED, standard axioms |
| ENDGAME E3 (part) | `shell_integral`, `inner_integrals`, stated without `CompSetting` (uniform in `κ`, `T` with `κT ≤ log 2`) | `Endgame/KernelIntegrals.lean` (dot W2) | PROVED, standard axioms |
| STOPS A (part) | `hier_stopped_ineq` (corrected left side: integral over `{0 < ζ_1}`) | `Stops/HierStopped.lean` | PROVED, standard axioms |
| ENDGAME E0 | sample space, stop constants, `IsGoodStop`, `CompSetting` and its definitions; `toSp_measurePreserving`, `IsGoodStop.mono` (field `dynkin` for all horizons) | `Endgame/Setting.lean` | PROVED, standard axioms |
| ENDGAME E4 (part) | `likelihood_transfer`, for a general law with entropy at most `E`; the form for `CompSetting` follows with `comp_entropy_time` | `Endgame/Likelihood.lean` | PROVED, standard axioms |
| STOPS A (part) | `hit_sign` | `Stops/HitSign.lean` | PROVED, standard axioms |
| ENDGAME E3 (part) | `initial_pair_close` | `Endgame/Close.lean` | PROVED, standard axioms |
| STOPS X1 | `exit_V` (velocity exits), with the common mesh reduction | `Stops/{ExitMass,ExitV}.lean` | PROVED, standard axioms |
| STOPS A5 | `exit_R_repulsive` | `Stops/ExitRepulsive.lean` | PROVED (dot W1), standard axioms |
| STOPS T1 | `exit_total_of`: total exit probability from `exit_V`, `exit_Q`, `exit_M`, `exit_R_attractive` | `Stops/Total.lean` | PROVED (dot W1), standard axioms; open inputs: `exit_Q`, `exit_M`, `exit_R_attractive` |
| LIMIT `dual_duhamel` | `dd_dual_test`: the formula for test functions | `Limit/{DualDuhamel,GradEndpoint,DualDuhamelMain}.lean` | test functions PROVED (standard axioms); **OPEN**: bounded Borel `G` (closure under bounded limits, mollification). Not in the root module |
| LIMIT `equation_part`, `prob_solution_is_B`; ENDGAME E1 `solution_data` | written | `Limit/{EquationPart,ProbIsB}.lean`, `Endgame/{SolutionUniform,SolutionData}.lean` | proofs complete **except** for the open input `dual_duhamel`; not in the root module |
| LIMIT mesh argument | `fubini_interval_bounded`, `mesh_limit` (generic inputs of `dual_duhamel`) | `Limit/MeshLemma.lean` | PROVED, standard axioms, in the root module |
| LIMIT endpoint `τ = 0` | `dd_inner_e_continuousOn` | `Limit/GradEndpoint.lean` | PROVED, standard axioms (root module: with `dual_duhamel`) |
| ENDGAME interfaces, E5 | `iid_bound_part_of`: part (b) from `StopExistsStatement`, `LabelsBoundStatement`, `CompBlockStatement`, `SwitchCostStatement` | `Endgame/{Statements,IidBound}.lean` | PROVED up to `dual_duhamel` (through `solution_data`); `IidBound` not yet in the root module |
| STOPS A3, files 1 and 2 | cut-offs, periodised test function | `Stops/{FirstDefs,FirstTest}.lean` | PROVED, standard axioms |
| ENDGAME E8 `occ_shell` | plan: 18 small lemmas, assembly compiled | `harness/blueprint/lean/OccShellPlan.lean` | OPEN, not yet assigned |
| STOPS T4 | `stop_in_original_variables`, from `ExitTotalStatement` | `Stops/Original.lean` | PROVED (dot W1), standard axioms, in the root module |
| ENDGAME E3, labels | `pair_reach_bound`, `mAct_le_reach`, `labels_bound` | `Endgame/Close.lean` | PROVED (dot W2), standard axioms, in the root module |
| ENDGAME E6, E9 | `entropy_case_part_of`, `empirical_part_of`, `entropy_range_part_of`; `main_statement_of`, `repulsive_claim_of`, `occupation_claim_of` (the frozen statements from the named parts) | `Endgame/{EntropyCase,EntropyRange,Assembly}.lean` | PROVED (parts as hypotheses), standard axioms, in the root module |
| ENDGAME E8, `occ_shell` | test function, majorants, dual bound for both signs; generator of a pair in relative variables | `Endgame/{OccDefs,OccTest,OccMaj,OccDual}.lean`, `Stops/PairGen.lean` | PROVED, standard axioms; pointwise bounds and assembly next |
| ENDGAME E3, E4 | `inner_bound`, `bias_bound`, `likelihood_transfer`, `Y_second_moment` (E2 facts as hypotheses) | `Endgame/{Inner,Bias,Integrand}.lean` | PROVED (dot W2), standard axioms, in the root module |
| ENDGAME E8, `occ_shell` | the time spent by a pair at distances `≤ 2h` is at most `C h³`; from `OccStar` (proved) and a good stop | `Endgame/{OccPointwise,OccShell}.lean` | PROVED, standard axioms; `OccShell` enters the root module after the stub of `dual_duhamel` is removed |
| STOPS A3/A4, dual bounds | `pair_dual_integral`, `pair_mu_bound`, `pair_flux_bound` | `Stops/FirstDual.lean` | PROVED, standard axioms, in the root module |
| ENDGAME E2 | `delta_good`, `comp_eq_original`, `comp_exchangeable` | `Endgame/{DeltaGood,CompPaths,CompExch}.lean` | PROVED, standard axioms, in the root module; `comp_entropy_time` in progress |
| LIMIT M1, `dual_duhamel` | the dual Duhamel formula for bounded periodic Borel test functions: smooth case, continuous case by convolution, Borel case by continuous periodic approximation a.e. for `f_t` and for Lebesgue | `Limit/{DualDuhamel,DualDuhamelMain,DualDuhamelBorel}.lean` | PROVED, standard axioms; the stub is removed, and all files of LIMIT and of the solution theory are in the root module |
| ENDGAME E8/E9, occupation | `occ_pair_of`, `occupation_part_of`: the frozen occupation statement follows from the existence of the stop alone | `Endgame/{OccMaj,OccDual,OccShell,OccPair,OccupationPart}.lean` | PROVED, standard axioms, in the root module |
| STOPS X4, X5: `exit_M`, `exit_Q` | exit through the maximal field (`≤ C N^{-1/5}`) and through the row sums (`≤ C N^{-5}`): one-tuple bound with the hierarchy, greedy selection, time mesh | `Stops/{ExitM,ExitQRow,ExitQ}.lean` | PROVED, standard axioms, in the root module; `exit_total` now depends on `exit_R_attractive` only |
| ENDGAME E2, complete | `comp_entropy_path`, `comp_entropy_time` (and the three above) | `Endgame/{CompEntropy,Comparison}.lean` | PROVED, standard axioms, in the root module |
| STOPS T5, `stop_exists_of` | signed flux and pair Dynkin formula for the original stop; the stop exists as soon as `exit_total` holds | `Stops/OriginalPair.lean` | PROVED (dot W1), checked, standard axioms, in the root module |
| ENDGAME E5, `integrand_bound` | the squared drift is bounded by the action and by the costs of labels and inner force; `integrand_cost_bound` keeps the two costs as parameters for E8 | `Endgame/Integrand.lean` | PROVED (dot W2), checked, standard axioms, in the root module |
| FORWARD E7, `forward_equality_repulsion` | for the repulsive sign the forward solution is the particle law | `Forward/PartW1.lean` | PROVED (dot W1), checked, standard axioms, in the root module |
| STOPS A3/A4, the hit | `exitMass_relabel`, `hit_lower`, `mu_speed` | `Stops/FirstHit.lean` | PROVED, standard axioms, in the root module |
| STOPS A3/A4, the generator | `gen_pointwise`, `grad_pointwise`, `isMaj_all` | `Stops/FirstGen.lean` | PROVED, standard axioms, in the root module |
| ENDGAME E5, `calA_bound` | Gronwall: the action is at most `C N^{17/25}`; reusable `calA_source_gronwall` | `Endgame/CalA.lean` | PROVED (dot W2), checked, standard axioms, in the root module |
| ENDGAME E6 | `comp_block_of_calA`, `comp_block_tv_of`, `switch_cost` | `Endgame/Block.lean` | PROVED, standard axioms, in the root module |
| ENDGAME E9, `repulsive_iid_bound` | **the frozen claim `RepulsiveIIDBoundClaim`** (propagation of chaos on path space for the repulsive sign, independent data, with rate) | `Endgame/Final.lean` | **PROVED, standard axioms, no open hypothesis** |
| ENDGAME E9, `all_frozen_of` | the four frozen claims from the three statements still open: exit estimate for attraction, forward part, path bound | `Endgame/Final.lean` | PROVED, standard axioms, in the root module |
| STOPS A3/A4, `exit_R_attractive` | exit through a first close approach, attraction: `≤ C e^{4M²}/log N` | `Stops/{FirstTerms,FirstFlux,FirstApproach,FirstUnion,FirstFinal}.lean` | PROVED, standard axioms, in the root module |
| ENDGAME, `stop_exists_all`, `iid_bound_all` | the good stop, and the bound for independent data with rate, **for both signs, without open hypotheses** | `Endgame/Final.lean` | **PROVED, standard axioms**; open: forward part, path bound |
| FORWARD E7, `forward_contraction` | contraction of the total variation from path space to one time, with the cemetery | `Forward/Contraction.lean` | PROVED, standard axioms, in the root module; hypothesis `IsProbabilityMeasure (initialMeasure fIn)` added to the blueprint statement (it follows from `IsInitialDensity`) |
| FORWARD E7, `forward_part_of` | the forward part, from the entropy case (hypothesis `0 < α` added, as in `main_statement_of`) | `Forward/Part.lean` | PROVED, standard axioms, in the root module |
| **MAIN**, `vpfp_main : VPFPMainStatement` | **the main theorem of Part C, both signs** | `Endgame/Final.lean` | **PROVED, no open hypotheses, standard axioms**. Of the four frozen claims only `OccupationClaim` is open: it needs `path_bound_part` (E8, dot W2) |
| RELEASE | `Challenge.lean` (statement in Mathlib's terms), `scripts/CompareStatements.lean`, `scripts/audit.sh`; `harness/AUDIT-FINAL.md` (comparison with the two papers) | | DONE, audit passes; to be repeated after `OccupationClaim` |
| E8, `path_bound_part` | the bound on path space of the companion note, `C (q_N + √(k N^{-1/3}))`, both signs | `Endgame/{Note,PathBound}.lean` | PROVED (dot W2), checked, standard axioms, in the root module |
| **ALL**, `all_frozen` | **`VPFPMainStatement ∧ RepulsionNoExplosionPart ∧ RepulsiveIIDBoundClaim ∧ OccupationClaim`** (the theorem of `Challenge.lean`) | `Endgame/Final.lean` | **PROVED, no open hypotheses, standard axioms; `scripts/audit.sh` passes.** Not formalised: see `AUDIT-FINAL.md`, section 0, item 5 |
| FULL BUILD | `lake build VPFPChaos` from source, 7555 jobs, then `scripts/audit.sh` | | PASSED 2026-12-23 at `6f3daf7` |

| R3 (range) | `Remark3.forward_range_part`: the forward equation for `k = o(N^{1/3})` | `Remark3/{Defs,Range}.lean` | PROVED (haikuC28), no hypotheses, standard axioms |
| R3 (part) | `trace_L1`, `phi_approx`, `trunc_approx`, `moment10_le` | `Remark3/{Trace,Approx,Moment}.lean` | PROVED (haikuC28), standard axioms |
| R3 (field) | `field_basic`, `field_tonelli`, `kernel_test_bound`, `rho_L13_bound`, `field_sup_bound` | `Remark3/Field.lean` | PROVED (haikuC28), standard axioms |
| R3 (integration by parts) | `concave_chain`, `ibp_x`, `ibp_v_grad`, `ibp_v_lap`, `ibp_pdeOp` | `Remark3/Ibp.lean` | PROVED (haikuC28), standard axioms |
| R3 (weak form) | `weak_super_time`, `weak_eq_pos` | `Remark3/Weak.lean` | PROVED (haikuC28), standard axioms |
| Remark 3 (R3.13, R3.14, R3.17, R3.18) | `pdeOp_lower` (with `0 ≤ R`), `mR_bounds`, `mR_continuousOn`, `mR_initial`, `riccati_bound` | `Remark3/MomentRest.lean` | PROVED (haikuC28), standard axioms; open: `mR_integral_ineq`, `mR_rate_bound`, then Limit and Main |
| Correction 2026-12-24 | brackets in `mRate` (`Remark3/Defs.lean`): the diffusion term was inside the integral over the cell | `Remark3/Defs.lean` | corrected, all Remark 3 files recompiled; see REMARK3.md |
| Remark 3 (R3.15) | `mR_integral_ineq` (79 lemmas) | `Remark3/MomentIneq.lean` | PROVED (haikuC28), standard axioms; open: `mR_rate_bound`, then Limit and Main |
| Remark 3 (R3.16, R3.21) | `mR_rate_bound`, `field_bounded_of` | `Remark3/{RateBound,Limit}.lean` | PROVED (haikuC28), standard axioms; open: `limit_R`, weak form, `smooth_isProbSolution`, `remark3`, `remark3_forward` |
| Remark 3 (R3.20) | `limit_R` | `Remark3/Limit.lean` | PROVED (haikuC34), standard axioms |
| Remark 3 (R3.21-R3.23) | `weak_form_zero`, `hFam_basic`, `Efield_identified`, `smooth_isProbSolution` | `Remark3/ShortTime.lean` | PROVED (haikuC34), standard axioms |
| **Remark 3** (R3.24, R3.25) | `remark3`, `remark3_forward` | `Remark3/Main.lean` | PROVED (haikuC34), standard axioms; Remark 3 complete |
| **Part C complete** | seven claims `Remark3.all_claims` = theorem of `Challenge.lean` (69 definitions, 86 constants compared, 0 differences); 4430 theorems, 0 open, standard axioms only (audit of 2026-12-24) | `Remark3/Claims.lean`, `Challenge.lean`, `scripts/audit.sh` | DONE |
