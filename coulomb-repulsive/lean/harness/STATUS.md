| P1 | `disjoint_tuple_test` | `Infra/Product/P1.lean` | PROVED (dot P), standard axioms |
| P2 `omit_rows` | simultaneous logarithmic row omission | `Infra/Product/P2.lean` | PROVED (dot P), checked, standard axioms |
| P3 `two_time_mass` | two-time conditional spatial mass, constants before `f` | `Infra/Product/P3.lean` | PROVED (dot P), checked, standard axioms |
| A01 `radialCutoff_exists`, B8 `entryBump_exists` | cut-off functions | `Likelihood/Average.lean`, `Blocks/Endgame.lean` | PROVED, checked, standard axioms |
| P5 | `conditional_signed_test`, `conditional_nonnegative_test`, `bad_colour_fraction` | `Infra/Product/P5.lean` | PROVED (dot P), checked, standard axioms; `Infra/Product` has no open statement |
| F2 (tube) | `collisionTube_bound` | `Infra/Flow/Tube.lean` | PROVED (dot W1), checked, standard axioms; to be connected with `Infra/Flow.lean` |
| B6 `radialLog_facts` | the radial logarithm and its derivatives | `Blocks/Impulse.lean` | PROVED, checked, standard axioms |
| F1, F2 | regular flow, collision tube, safe windows, a.e. good set (`safeWindow_agreement`, `safeWindow_aeeventually`, `goodInitial_characterize`, `particleFlow_eventually`) | `Infra/Flow/{Core,Regular,Tube,Good}.lean` | PROVED (dot W1), checked, standard axioms; to be connected with `Infra/Flow.lean` |
| F1–F3 `Infra/Flow.lean` | flow of the particles: a.e. good set, group, Borel, preservation of volume, density of the law | `Infra/Flow/{Defs,Core,Regular,Tube,Good,Density}.lean` | PROVED (dot W1), checked, standard axioms; open in this file: `referenceFlow_exists` |
| V2 `Infra/Coarea.lean` | Sard on a line, finiteness of deep excursions, coarea with weights, measurable enumeration, increments and pairing of crossings | `Infra/Coarea/{Defs,V2}.lean` | PROVED (dot P), checked, standard axioms; no open statement in the file |
| LIKELIHOOD A04 | `markLaw_facts`, `score_velocity_cancel`, `centredScore_facts`, `cutoff_mean_bias` | `Likelihood/Identity.lean` | PROVED (haikuC26), standard axioms |
| S2 `referenceFlow_exists` | flow of the characteristics on the padded window, transport of the law | `Infra/Flow/Reference.lean` | PROVED (dot W1), checked, standard axioms; **no open statement left in `Infra/Flow.lean`** |
| STRESS D5, D7 | `correction_primitive_facts`, `chord_slack` | `Stress/{CorrectionPrimitiveProof,ChordSlackProof,Correction}.lean` | PROVED (haikuC25), standard axioms |
| LONG G3 | `affine_green_error`, `green_neumann` | `Long/{AffineGreenProof,GreenNeumannProof,ChordLength}.lean` | PROVED (haikuC27), standard axioms |
| STEP (geometry) | `component_geometry`, `physical_component_measurable` | `Step/Geometry.lean` | PROVED (haikuC26), standard axioms |
| F5 `Likelihood/Stop.lean` | stopping time, transfer of the likelihood, tests at the stopping time, path caps | `Likelihood/Stop.lean` | PROVED (dot W1), checked, standard axioms; file closed |
| V1 `projected_virial` | projected virial estimate | `Step/Virial/{Defs,Proofs}.lean` | PROVED (dot P), checked, standard axioms |
| D8 (part) | reductions of the pressure to determinants | `Stress/Pressure/*.lean` | PROVED (dot P); `projected_determinant_bound`, `cube_matrix_identity` depend on `Infra/Convex` |
| D1 `action_facts` | the action is integrable and nonnegative | `Stress/Setting.lean` | PROVED (haikuC25), standard axioms |
| `step_extrema_facts` | extrema over a step | `Step/Prices.lean` | PROVED (haikuC26), standard axioms |
| `radial_groundstate_transform` | transformation with the ground state | `Long/ChordLength.lean` | PROVED (haikuC27), standard axioms |
| X2, X3 (part) | support volume, limit of slope images, proximal map | `Infra/Convex/*.lean` | PROVED (dot W2) in `ConvexProof`, not yet connected with the interface |
| A04 `outermost_test` | concentration of the outermost part | `Likelihood/Outer/A04.lean` | PROVED (dot W1), checked, standard axioms |
| D8 (part) | the pressure entries are measurable and integrable | `Stress/Pressure/Meas.lean` | PROVED (dot P), checked |
| A01 `primitive_transport` | transport of the averaged pair kernel | `Likelihood/{TransportCalc,TransportProof,PrimitiveProof,Average}.lean` | PROVED (haikuC23), standard axioms |
| D4 (part) | `stress_chord_first`: the acceleration bound, first half of `stress_chord_bound` | `Stress/Correction.lean` | PROVED (haikuC25); second half open |
| LONG | `convex_shell_time` (time of a convex function in a shell) | `Long/{ConvexShellProof,ChordLength}.lean` | PROVED (haikuC27), standard axioms |
| D8 (part) | translation of tests, exchange of integrals for the smeared action | `Stress/Pressure/Translate.lean` | PROVED (dot P), standard axioms |
| A02 | `characteristic_visit`: time spent close together by two reference paths | `Likelihood/{VisitProof,Average}.lean` | PROVED (haikuC23), standard axioms |
| A05 (part) | regularity of flow and score, rows of the middle kernel | `Likelihood/Outer/{Regularity,MiddleKernel}.lean` | PROVED (dot W1), standard axioms |
| X4, X5 (part) | `mixed_plane_minors`, `rankOne_sine`, `trace_det_amgm`, `determinant_superadditive` | `Infra/Convex/FiniteDim.lean` | PROVED (dot P), standard axioms; to be connected with `Infra/Convex.lean` |
| D-LIK identity | `likelihood_identity`: the likelihood ratio along good paths, its derivative and a priori bounds | `Likelihood/{IdentityProof,Identity}.lean` | PROVED (haikuC26), standard axioms; `Identity.lean` is closed |
| X1–X5 | `Infra/Convex.lean` connected with its proofs: 16 of 22 closed | `Infra/Convex/*.lean` | standard axioms (W2, P); open: six names, see ORDERS |
| C5 (S1, S2) | adjacency of cubes, number of connected sets of cubes | `Step/Shapes/{Defs,Adjacency,Walks}.lean` | PROVED (haikuC26), standard axioms; five definitions moved from `Step/Geometry.lean` with unchanged text |
| A03 (first part) | `primitive_shell_bounds` | `Likelihood/{ShellProof,Average}.lean` | PROVED (haikuC23), standard axioms |
| LONG | `radial_repulsion_lower` (elementary strong monotonicity of the core force) | `Long/{RadialProof,ChordLength}.lean` | PROVED (haikuC27), standard axioms; `ChordLength.lean` is closed |
| G5 | `full_relative_force` | `Long/{ForceBounds,Observations}.lean` | PROVED (haikuC27), standard axioms |
| D8 | `projected_stress_facts`, `cube_matrix_identity` | `Stress/Pressure/{Convolution,Assemble}.lean` | PROVED (dot P), standard axioms |
| C5 (S3–S5) | one-particle moments, grid null set, factorisation for a fixed family of cubes | `Step/Shapes/{Moments,Grid,Factor}.lean` | PROVED (haikuC26), standard axioms |
| A05 (part) | derivative of the raw and centred middle primitive, rows, finite chain algebra | `Likelihood/Outer/{VisitRows,RawGradient,CentreGradient,RawPrimitive,CentreAverage,RawRows,ChainAlgebra}.lean` | PROVED (dot W1), standard axioms |
| D9 | `cube_pressure_bound`, conditional on `determinant_integrability` | `Stress/Pressure/{CubeMeasure,CubeBound}.lean` | reduction PROVED (dot P) |
| G5 | `tent_height_facts` | `Long/{TentBounds,Observations}.lean` | PROVED (haikuC27), standard axioms |
| A05 (part) | time-averaged velocity derivative of the raw middle primitive, `O(τ/R²)` | `Likelihood/Outer/A05Bounds.lean` | PROVED (dot W1), standard axioms |
| D12 | `cube_plane_bound`, conditional on `determinant_integrability` | `Stress/Pressure/{GridMeas,Plane}.lean` | reduction PROVED (dot P) |
| G2 | `observation_mass` | `Long/Observations.lean` | PROVED (haikuC27), standard axioms |
| FAST blueprint | 85 lemmas for the 12 statements of `Fast/{Metric,Passages}`, about 6800 lines | `harness/blueprint/{FAST-PROOFS.md, lean/FastProofs.lean}` | approved; writers start with layer 0 and the metric chain |
| D10 (part) | scaled kinetic close-pair estimate on translated grids | `Stress/Pressure/{GridJoint,Line}.lean` | PROVED (dot P), standard axioms |
| G1 | `long_or_fast` | `Long/Observations.lean` | PROVED (haikuC27), standard axioms |
| C5 | `cube_shape_test`: number and speeds of particles in disjoint connected families of cubes, exponentially small exception | `Step/Shapes/{Union,Final}.lean`, `Step/Geometry.lean` | PROVED (haikuC26), standard axioms |
| X3 | `subgradient_ae_expansion`, `slopeImage_volume_bound` | `Infra/Convex/{ProxTaylor,SlopeVolume}.lean` | PROVED (dot W2), connected, standard axioms |
| X5 | `determinant_widths` | `Infra/Convex/Widths.lean` | PROVED (chief), standard axioms; open in `Infra/Convex`: `smooth_hessian_approx`, `determinant_integrability`, `density_hessian_lower` |
| A05 (first part) | `middleGrad_bounds` | `Likelihood/Outer/GradBounds.lean` | PROVED (dot W1), standard axioms |
| A03 | `primitive_product_test`: power gain for the averaged pair sums, exponentially small exception (exponent δ/200) | `Likelihood/{ProductTestProof,Average}.lean` | PROVED (haikuC23), standard axioms; `Likelihood/Average.lean` is closed |
| A05 | `middle_primitive_chain` | `Likelihood/Outer/Chain*.lean` | PROVED (dot W1), standard axioms; A05 is closed |
| G3 | `observation_incidence` (constant 6400) | `Long/Observations.lean` | PROVED (haikuC27), standard axioms |
| D4/D5 (part A) | absolutely continuous calculus: 6 lemmas | `Stress/Chord/Calculus.lean` | PROVED (haikuC30), standard axioms |
| D10 | `stress_line_fast`, conditional on `determinant_integrability` | `Stress/Pressure/*.lean` | reduction PROVED (dot P) |
| STRESS-REST blueprint | 53 lemmas for `excursion_budget_facts`, `transition_correction_bound`, `stress_action_bound`, `growing_work_bound`, `removable_work_bound`, about 5000 lines | `harness/blueprint/{STRESS-REST.md, lean/StressRest.lean}` | approved; order A, B, C, D; first move into the library the counting lemmas M5.1, M5.3, M5.5 and P2.1, P2.2 of FastProofs |
| C4 (E1, E2) | mean, second moment and cross moment of the truncated kernel; fibre form of the Bernstein inequality | `Step/Exterior/{Kernel,Mean,Bernstein}.lean` | PROVED (haikuC29), standard axioms |
| X3 | `density_hessian_lower` | `Infra/Convex/DensityHessian.lean` | PROVED (dot W2), connected, standard axioms; open in `Infra/Convex`: `smooth_hessian_approx`, `determinant_integrability` |
| D11 | `stress_line_mix`, conditional on `determinant_integrability` | `Stress/Pressure/Mix*.lean` | reduction PROVED (dot P) |
| A06 (part) | row and pair tests, near and far force rows, exponents | `Likelihood/Outer/{RowTests,PairTest,NearForce,NearAlgebra,NearScales,NearConfidence,NearNumerical}.lean` | PROVED (dot W1), standard axioms |
| G5 | `observation_normalization` | `Long/Observations.lean` | PROVED (haikuC27), standard axioms |
| LONG-CHORD blueprint | nine lemmas for `long_chord_lower`; the theorem moves with unchanged text to `Long/ChordLower.lean` (import order) | `harness/blueprint/LONG-CHORD.md` | written by the chief; haikuC31 proves |
| X4 (first part) | `smooth_hessian_approx` | `Infra/Convex/{Mollifier,MollifierHessian,MollifierQuadratic,SmoothApprox}.lean` | PROVED (dot W2), connected, standard axioms; the only open statement of `Infra/Convex` is `determinant_integrability` |
| G5 (L4) | time spent in a radial shell, form without change of variable; `long_chord_lower` moved unchanged to `Long/ChordLower.lean` | `Long/Chord/Traversal.lean` | PROVED (haikuC31), standard axioms |
| D12 (budgets W and T) | conditional on `cube_pressure_bound` and `stress_line_fast` | `Stress/Pressure/{BudgetScalars,BudgetW,Transverse*,BudgetTScalars,BudgetT}.lean` | reduction PROVED (dot P), standard axioms |
| A06 | `middle_near_repeated_test` | `Likelihood/Outer/Near*.lean` | PROVED (dot W1), standard axioms |
| STRESS-CHORD part B | weights and test functions: `stressMu_facts`, `stressPsi_facts`, `velocityWeight_facts`, `frame_sum`, `force_vs_mu`, `projection_norms`, `spaceTimeVector_linear`, `hessian_symm`, `hessian_cauchy`, `norm_gradient_le` | `Stress/Chord/Weights.lean` | PROVED (haikuC30), standard axioms |
| LONG-PROOFS blueprint | 99 lemmas for the remaining 15 statements of `Long/*`; truth check: no statement issue | `harness/blueprint/LONG-PROOFS.md`, `lean/LongProofs.lean` | approved |
| D4 (file structure) | definitions and helper lemmas of `Stress/Correction.lean` moved verbatim to `Stress/Chord/Defs.lean`; all dependents recompiled | `Stress/Chord/Defs.lean` | done |
| C4 (E3–E6) | exterior test: conjunct 1 (`Conjunct1`, `Row`), counts (`Count`), separated centres with conditional Bernstein (`Sep`), covering (`Cover`); 64 lemmas | `Step/Exterior/*.lean` | PROVED (haikuC29), standard axioms; open: constants, E7, E8 |
| A07 (supporting estimates) | truncated force, row and Gram bounds, colouring, source event | `Likelihood/Outer/Distinct*.lean` | PROVED (dot W1), standard axioms; open: `middle_distinct_test` |
| D12 | `stress_three_budgets` | `Stress/Pressure/Budget*.lean`, `Stress/Pressure.lean` | proved (dot P) from `stress_action_bound` and `determinant_integrability`, which are open |
| A07 | `middle_distinct_test` | `Likelihood/Outer/Distinct*.lean` | PROVED (dot W1), standard axioms |
| D13 | `stress_continuation` | `Stress/Pressure/Continuation.lean` | proved (dot P) from `excursion_budget_facts`, `stress_action_bound`, `determinant_integrability`, which are open |
| STRESS-CHORD part C | regularity along the paths: `scaledAccel_intervalIntegrable`, `scaledV_repr`, `path_regularity`, `pair_radius_regularity`, `mu_path`, `weight_path` | `Stress/Chord/Paths.lean` | PROVED (haikuC30), standard axioms |
| Audit 2026-12-24 | all declarations of all tracked files: 1790 theorems closed, 72 open, 7 depend on open ones, no forbidden axiom | | done |
| G5 (L1–L3, L5–L7) | affine form of the observation measure, C² extension of the relative path, acceleration bound; time at small distance of a close label, dyadic sum, small ranks (20 lemmas) | `Long/Chord/{Base,Close}.lean` | PROVED (haikuC31), standard axioms; open: L8, L9 |
| G5 (L8) | labels that leave: `leave_weight` (constant 128) | `Long/Chord/Leave.lean` | PROVED (haikuC31), standard axioms; open: L9 |
| F (metric, M1) | `softmax_test_facts`: gradient and Hessian of the softmax test, convexity, Lipschitz bound; definitions moved verbatim to `Fast/Metric/Defs.lean` | `Fast/Metric/{Support,Softmax,Derivatives,VarianceBounds,Admissible}.lean` | PROVED (dot P), standard axioms |
| STRESS-CHORD part D | `chordGap_bounds`, `chordGap_derivatives`, `chord_jensen` | `Stress/Chord/Gap.lean` | PROVED (haikuC30), standard axioms |
| Correction 2026-12-24 | brackets in the blueprint statement `pair_chord_ibp`; scan of all definitions and statements of Parts A–D: no other case | `harness/blueprint/lean/StressChord.lean` | corrected before use |
| X1–X5 | convex interface `Infra/Convex.lean`: `determinant_integrability` proved, no open statement left | `Infra/Convex/{DeterminantPowers,HessianAction,DeterminantIntegrability}.lean` | PROVED (dot W2), standard axioms |
| F (metric, M2) | level sets, softmax mass, variance lower bound, `energy_ge_slope_gap` | `Fast/Metric/{LevelSet,Mass,Clusters,Probability,VarianceLower,Energy}.lean` | PROVED (dot P), standard axioms |
| D8–D11 | `projected_determinant_bound`, `cube_pressure_bound`, `cube_plane_bound`, `stress_line_fast`, `stress_line_mix` | `Stress/Pressure.lean` | PROVED unconditionally (dots P, W2), standard axioms (after rebuild) |
| CORRECTION 2026-12-24 | `shell_variation_test`: order of constants, `∃ B C K, ∀ Cdel Kdel, ∃ γ N₀` | `Restart/Variations.lean` | statement corrected by the chief, unused before; see RESTART-PROOFS.md |
| RESTART-PROOFS blueprint | 85 lemmas for the 10 open statements of `Restart/*` | `harness/blueprint/RESTART-PROOFS.md`, `lean/RestartProofs.lean` | approved |
| Audit 2026-12-24 (2) | 1949 theorems closed, 70 open, no forbidden axiom | | done |
| A08 | `exterior_integral`; the likelihood section A01–A08 has no open statement | `Likelihood/Outer/Exterior*.lean`, `Likelihood/Outer.lean` | PROVED (dot W1), standard axioms |
| F6 (M3) | `convex_gap_metric` | `Fast/Metric/{GapCurve,ACMetric}.lean`, `Fast/Metric.lean` | PROVED (dot P), standard axioms |
| C4 | `exterior_step_test`; `Step/Geometry.lean` has no open statement | `Step/Exterior/{Final,Asym,Main,Inst,Assemble}.lean`, `Step/Geometry.lean` | PROVED (haikuC29), standard axioms |
| STEP-REST blueprint | 38 lemmas for the 4 open statements of `Step/*`; no statement issue; two routes shortened (maximal speed, packing of retained labels), as in the paper | `harness/blueprint/STEP-REST.md`, `lean/StepRest.lean` | approved |
| M4 | `marked_metric_bound` | `Fast/Metric/Marked*.lean`, `Fast/Metric.lean` | PROVED (dot P), standard axioms |
| P3.1, P3.2; STRESS-REST A1 | velocity integral, relative force cancellation; `c1_extension` | `Fast/Impact/*`, `Stress/Rest/Extension.lean` | PROVED (dots P, W1), standard axioms |
| F8a | `fast_speed_geometry` | `Fast/Impact/{Oscillation,SpeedGeometry}.lean`, `Fast/Passages.lean` | PROVED (dot P), standard axioms |
| G5 | `long_chord_lower` (L1-L9) | `Long/Chord/*.lean`, `Long/ChordLower.lean` | PROVED (haikuC31), standard axioms; one local `maxHeartbeats 4000000` |
| STRESS-REST A2-A7 | C1 extension of the radius, horizon, measurability and enumeration of the level budget | `Stress/Rest/{Radius,Weight,Enumeration}.lean` | PROVED (dot W1), standard axioms |
| P4.1-3, P4.8 | cross norm, regularity of the normalised direction | `Fast/Impact/{CrossNorm,Direction}.lean` | PROVED (dot P), standard axioms |
| RESTART-PROOFS C (TB) | `primitive_tiny_ball`, and 8 pure lemmas of part A; definitions moved verbatim to `Restart/Shell/Base.lean` | `Restart/Shell/*.lean`, `Restart/Shells.lean` | PROVED (haikuC32), standard axioms |
| P4 | `impact_geometry` | `Fast/Impact/{ImpactAC,Variation,Endpoints,ImpactBound}.lean`, `Fast/Passages.lean` | PROVED (dot P), standard axioms |
| STRESS-REST A8-A14, B0, B3 | A11-A13, `theta_facts`, `crossing_sum_telescope` proved; A8, A9, A10, A14 reduced to `retained_card_le` and `excursion_cost_le` | `Stress/Rest/*.lean` | dot W1, standard axioms |
| RESTART-PROOFS RD2, RD4, RD5 | profile bounds, unit force bounds, Lipschitz bound off spheres | `Restart/Shell/{Decompose,Lipschitz}.lean` | PROVED (haikuC32), standard axioms |
| F8c | `weighted_triple_tensor` | `Fast/Impact/{MixedTrace,TensorLoewner,TripleTensor}.lean`, `Fast/Passages.lean` | PROVED (dot P), standard axioms |
| LONG-PROOFS B | `finite_centre_chains`, `direction_law_facts`, `direction_chain_bound`; definitions moved verbatim to `Long/GroupDefs.lean` | `Long/Pure/{Cross,Scales}.lean`, `Long/Chains/*.lean`, `Long/Groups.lean` | PROVED (haikuC33, finiteness by the chief), standard axioms |
| D2 | `excursion_budget_facts` (moved verbatim to `Stress/BudgetFacts.lean`); `retained_card_le`, `frame_weight_sum`, `excursion_cost_le` | `Stress/Rest/*.lean`, `Fast/Count/Basic.lean` | PROVED (dot W1), standard axioms |
| D4 | `stress_chord_bound` (STRESS-CHORD parts B-E) | `Stress/Chord/{Weights,Paths,Gap,Budget}.lean`, `Stress/Correction.lean` | PROVED (haikuC30), standard axioms |
| B2, P6 (part) | `signed_level_coarea`; force rotation, shells, triple cubes, active durations | `Stress/Rest/{SignedCoarea,CompleteEnum,PairLevel}.lean`, `Fast/Impact/{ForceRotation,TripleShell,TripleCube,ActiveGood}.lean` | PROVED (dots W1, P), standard axioms |
| LONG-PROOFS A (part) | 10 pure lemmas for the groups (cubes, scales, bootstrap, dominated densities) | `Long/Pure/{Cubes,Scales,Convex}.lean` | PROVED (haikuC33), standard axioms |
| BLOCKS | `EntryTraceValid.cut`: the trace cut between two simultaneous entries is a valid trace of the shortened block; no statement of `Blocks/*` has to change | `Blocks/Truncate.lean` | PROVED (chief), standard axioms |
| P1 | `active_duration_finite`, `fast_ranks` | `Fast/Count/{RankDuration,RankSums,RankThreshold,Ranks}.lean`, `Fast/Passages.lean` | PROVED (dot P), standard axioms |
| STRESS-REST B4 | `pair_level_formula` | `Stress/Rest/PairSpecialize.lean` | PROVED (dot W1), standard axioms |
| RESTART-PROOFS RD6 (part), RD7 | pieces of the near force, `lower_piece_valid` | `Restart/Shell/{Pieces,Lower}.lean` | PROVED (haikuC32), standard axioms |
| STRESS-CHORD F13, F18, F19 | `theta_frame_sum`, `transition_eq`, `action_eq_and_pressure_le` | `Stress/Chord/CorrectionBudgets.lean` | PROVED (dot W1), standard axioms |
| BLOCKS GB2a-c | `activePrefix_card_succ`, `cap_induction`, `cap_all_times` | `Blocks/Entries/Induction.lean` | PROVED (chief), standard axioms |
| RESTART-PROOFS RD8 | `upper_piece_valid` | `Restart/Shell/Upper.lean` | PROVED (haikuC32, haikuC35), standard axioms |
| STRESS-CHORD F1 | `locA_facts` | `Stress/Chord/CorrectionLocal.lean` | PROVED (haikuC30), standard axioms |
| STRESS-CHORD F2, F3 | `hessian_symm` (already in `Chord/Weights.lean`), `force_interpolation` | `Stress/Chord/CorrectionLocal.lean` | PROVED (haikuC30), standard axioms |
| P2.2, P6.3, P6.5, P6.6 | `retained_tsum_swap`, `impact_cross_budget`, `omega_near_budget`, `omega_fastsource_budget` | `Fast/Count/Swap.lean`, `Fast/Impact/{GoodRanks,NearBudget,CrossBudget,FastSourceBudget}.lean` | PROVED (dot P), standard axioms |
| STRESS-REST B1, STRESS-CHORD F13-F19 | `correctionIntegrand_sum_le`, `phi_boundary`, `remB_budget`, `remCD_budget`, `remE_budget` | `Stress/Rest/CorrectionBound.lean`, `Stress/Chord/CorrectionBudgets.lean` | PROVED (dot W1), standard axioms |
| Setting | `linear_core_residence` | `Setting/Law.lean` | PROVED (chief), standard axioms |
| move | `correction_primitive_facts` moved verbatim from `Stress/Correction.lean` | `Stress/Chord/Primitive.lean` | (haikuC30) |
| LONG-PROOFS GM1a, b, d | `residence_side`, `derivative_mean_bound`, `relative_bounds_at_centre` (`LongData` written out) | `Long/Group/Relative.lean` | PROVED (haikuC33), standard axioms |
| P2 | `fast_exterior_discard`, `bad_excursion_count_le` | `Fast/Count/Exterior.lean`, `Fast/Passages.lean` | PROVED (dot P), standard axioms |
| RESTART-PROOFS RD9 | `interface_shell_valid` | `Restart/Shell/Interface.lean` | PROVED (haikuC35), standard axioms |
| LONG-PROOFS GM5, GM6 | `at_most_two_centres_per_key`, `at_most_four_centres_per_pair` | `Long/Group/Centres.lean` | PROVED (haikuC33), standard axioms |
| B-shell | `restart_shell_decompose` (RD10 `residual_piece_props`, RD11 assembly) | `Restart/Shell/{Residual,Assembly}.lean`, `Restart/Shells.lean` | PROVED (haikuC35), standard axioms |
| STRESS-REST B8, B9a, B9d | `fast_endpoint_excursions`, `correctionIntegrand_split_of_mem`, `i1CoreDeriv_le` | `Stress/Rest/{FastEnds,RetainedSplit}.lean` | PROVED (dot W1), standard axioms |
| STRESS-REST B6, B10 | `frozen_level_budget` (exact), `generic_shallow_part_le` (analytic part of B6) | `Stress/Rest/{FrozenBudget,Shallow}.lean` | PROVED (dot W1), standard axioms |
| G7 | `group_midpoint_facts` (GM7 diameter, GM8 overlap, GM9 incidence) | `Long/Group/Centres.lean`, `Long/Pure/Cubes.lean`, `Long/Groups.lean` | PROVED (haikuC33), standard axioms |
| RESTART-PROOFS RS, VT3, VT8a | `clip_norm_le`, `double_time_integral`, `colour_average_identity`, `signed_colour_average` | `Restart/Pure/{Clip,Calculus,Colour}.lean` | PROVED (haikuC35), standard axioms |
| M5, P6.4 | `trim_frame_budget`, `omega_exterior_budget`, cube averaging for P6.10 | `Fast/Metric/{FrameTail,TrimAffine,TrimBudget}.lean`, `Fast/Impact/{ExteriorBudget,ShellGrid,ShellGridTime,ShellWeights}.lean` | PROVED (dot P), standard axioms |
| STRESS-REST B9b, STRESS-CHORD F10 (parts) | direction variation; parametric chord integral along an AC path | `Stress/Rest/DirectionVariation.lean`, `Stress/Chord/CorrectionDeriv.lean` | partial (dot W1), standard axioms |
| STRESS-CHORD F4-F7 | `pair_decomp`, `E1_E3_bound`, `E2_E4_bound`, `pair_pressure_le` | `Stress/Chord/CorrectionPointwise.lean` | PROVED (haikuC30), standard axioms |
| P6.10 | shell sums, all dyadic shells | `Fast/Impact/Shell{Specialize,Force,Meas,Integral,Dyadic,Series,Budget,Uniform}.lean` | PROVED (dot P), standard axioms |
| LONG-PROOFS GT2, GT4 (1-4), GT5, GT7, GT10, GT11 | `centre_step_bound`, `group_base_geometry_core`, `group_inner_contains`, `localCount_comparison`, `weighted_cs`, `inverse_depth_integral` | `Long/Group/Tent.lean` | PROVED (haikuC36), standard axioms |
| RESTART-PROOFS task 3 (VT7, VT8, CP6, CP7 and lists, good sets, short intervals) | `signed_colour_average(_sources)`, `positive_colour_average`, `colour_lists_union`, `shortIntervals_facts`, `sampleGood_inter`, `canonical_arith`, `pairSum_remove_bound` | `Restart/Pure/{Colour,Positive,Lists,Intervals,Good,Canon,Pairs}.lean` | PROVED (haikuC35), standard axioms |
| P6 `fast_impact_budget` | impact bound for fast passages, also with `T ≤ N^{1/2}` (`fast_impact_budget_half`) | `Fast/Impact/{RotationBudget,RotationSum,ImpactCharge,ForceSum,ImpactScalars,ImpactAssemble,ImpactHalf}.lean`, `Fast/Passages.lean` | PROOF WRITTEN (dot P); the only open input is `stress_action_bound` |
| Restart and blocks definitions | moved verbatim upstream of the frozen theorems | `Restart/Defs.lean`, `Blocks/Defs.lean` | DONE; no statement changed |
| STRESS-CHORD F8, F9 | `phi1_velocity_split`, `phi1_ac_deriv` | `Stress/Chord/CorrectionSplit.lean` | PROVED (haikuC30), standard axioms |
| STRESS-CHORD F11, F12 | `phi2_ac_deriv`, `corrPhi_ac_deriv` | same file | PROVED FROM F10 (binder `hci` = statement of `ci_ac_deriv`, W1) |
| `construct_entries` (group EN) | construction of the entry list of a growing block | `Blocks/Entries/{Basic,Prefix,Extend,Construct}.lean`, `Blocks/Selection.lean` | PROVED (haikuC37), standard axioms |
| RESTART ST0 | `field_contDiff_two`: the reference field is C² in space | `Restart/Infra/Field.lean` | PROVED (haikuC35), standard axioms |
| **`pair_correction_bound`** (D5) | F4-F21, with F10 `ci_ac_deriv` (W1) | `Stress/Chord/{CorrectionDeriv,CorrectionAssemble}.lean`, `Stress/Correction.lean` | PROVED (haikuC30, dot W1), standard axioms |
| P7.1-P7.8 | frame paths, velocity oscillation, affine chord slack | `Fast/Passage/{Basic,Gap,Velocity,AffineFrame}.lean` | PROVED (dot P), standard axioms |
| LONG-PROOFS GT8 | `group_pair_comparison` | `Long/Group/Pair.lean` | PROVED (haikuC36), standard axioms |
| P7 `fast_passage_bound` | complete fast passage bound, also with `T ≤ N^{1/2}` (`fast_passage_bound_half`) | `Fast/Passage/*.lean`, `Fast/Passages.lean` | PROOF WRITTEN (dot P); section FAST has no own `sorry`; only open input `stress_action_bound` |
| STRESS-REST B5, B6 | `correctionIntegrand_ftc`, `shallow_part_le` | `Stress/Rest/CorrectionFTC.lean` | PROVED (dot W1), standard axioms |
| D3a `stress_action_bound` | stress action bounded by the budget | `Stress/Rest/ActionBound.lean`, `Stress/Correction.lean` | PROOF WRITTEN (haikuC39); only open input `transition_correction_bound` (W1); `fixedStressParams` moved verbatim to `ActionBound.lean` |
| STRESS-REST B7 | `shell_derivative_budget` | `Stress/Rest` | PROVED (dot W1), standard axioms |
| RESTART ST1 `reference_flow_C11` | reference flow C^{1,1} in the initial phase, with a uniform bound of D²E | `Restart/Infra/{FieldBounds,FlowC11}.lean` | PROVED (haikuC38), standard axioms |
| LONG-PROOFS GT9 | `group_mass_facts` (conjuncts 7, 8 of `group_tent_facts`) | `Long/Group/Mass.lean` | PROVED (haikuC36), standard axioms; only GT12 (velocity variation) left |
| STEP-REST RP1 | `relative_scale_facts` | `Step/Rest/Scales.lean` | PROVED (dot P), standard axioms |
| BLOCKS LG1, LG4, LG5, LG7 | `launch_edge_probability`, `phase_cap_tail`, `ball_grid_reduction`, `heavy_batches_omit` | `Blocks/Launch/{Edge,Prob,Cap,Grid,Omit}.lean` | PROVED (haikuC37), standard axioms |
| STRESS-REST G1, G4, G5, G6, G10 | `growingImpulse_le_full`, `growing_spatial_term`, `growing_fast_part`, `transverse_budget`, `growing_endpoint_cost` | `Stress/Rest/Growing/{Defs,Bounds}.lean` (definitions of `Stress/Work.lean` moved verbatim, also `Stress/Rest/Removable/Defs.lean`) | PROVED (haikuC39), standard axioms |
| STRESS-REST G3 | `chord_interpolation` | `Stress/Rest/Growing/Chord.lean` | PROVED (haikuC39), standard axioms |
| RESTART-PROOFS ST3 | `shell_visit_mean` | `Restart/Shell/Taylor/Visit.lean` | PROVED (haikuC38), standard axioms |
| STEP-REST RP8 and generic parts of RP3, RP4 | `price_sum_algebra` (for any finite index type), `time_gap_from_velocity`, `dwell_sublevel_measure`, `dwell_inverse_square`, `dwell_inverse_linear`, `nested_time_integral`, `double_dwell_of_single` | `Step/Rest/{PriceAlgebra,DwellGap,DwellMeasure,DoubleDwell}.lean` | PROVED (dot P), standard axioms; RP3, RP4 for the reference path open |
| BLOCKS LG2 | `connected_set_probability` | `Blocks/Launch/{Chain,Connect}.lean` | PROVED (haikuC37), standard axioms |
| STRESS-REST B9b, B9c | `retained_i1_variation`, `retained_i2_variation` | `Stress/Rest/{FrozenFTC,AffineVariation}.lean` | PROVED (dot W1), standard axioms; for `transition_correction_bound` the splitting and the assembly are left |
| STEP-REST SM1-SM4, RP2, RP3 | `geometric_output_mono`, `geometric_output_restrict`, `stepAbsoluteError_mono`, `remove_components`, `edge_price_consequences`, `reference_pair_dwell` | `Step/Rest/{Monotonicity,RemoveComponents,EdgePrices,ReferenceDwell}.lean` | PROVED (dot P), standard axioms |
| BLOCKS LG6 | `ball_batch_tail` | `Blocks/Launch/Ball.lean` | PROVED (haikuC37), standard axioms; LG3 and LG8 left for `launch_group_test` |
| STEP-REST RP4, core visit | `reference_pair_double_dwell`, `core_visit_fast`, `reference_core_time_gap` | `Step/Rest/{DoubleDwellActual,CoreVisit}.lean` | PROVED (dot P), standard axioms |
| STRESS-REST B11, first part | `shallow_finset_abs_le`, `retained_endpoint_variation` and integrability | `Stress/Rest/TransitionBounds.lean` | PROVED (dot W1), standard axioms |
| RESTART-PROOFS ST2 | `shell_visit_and_primitive_bound` | `Restart/Shell/Taylor/Primitive.lean` | PROVED (haikuC38), standard axioms |
| Long/Groups `group_tent_facts` | tents, pair comparison, mass and velocity variation of a group | `Long/Group/{Tent,Pair,Mass,Velocity}.lean`, `Long/Groups.lean` | PROVED (haikuC36), standard axioms; Part D: 43 open library statements |
| STRESS-REST G7 | `radial_ibp` | `Stress/Rest/Growing/{RadialAC,Radial}.lean` | PROVED (haikuC39), standard axioms |
| STEP-REST RP7, core part | `core_power_dwell`, `reference_core_power_dwell` | `Step/Rest/CoreDwell.lean` | PROVED (dot P), standard axioms; pointwise RP5 and the assembly of RP7 open |
| Stress/Correction `transition_correction_bound` | B9a `correctionIntegrand_split`, B11 `transition_correction_bound_assembly` | `Stress/Rest/TransitionAssembly.lean`, `Stress/Correction.lean` | PROVED (dot W1), standard axioms, statement unchanged; `Stress/Correction.lean` has no open statement. Local `maxHeartbeats`: 3000000 (three theorems of TransitionAssembly), 1000000 (`retained_endpoint_variation`), 2000000 (`i1StateInner_directional`). Part D: 42 open library statements |
| RESTART-PROOFS ST4 | `shell_annulus_mean` | `Restart/Shell/Taylor/Annulus.lean` | PROVED (haikuC38), standard axioms |
| Long/Groups `group_observer_bound` | GO1-GO4 | `Long/Group/Observer.lean`, `Long/Groups.lean` | PROVED (haikuC36), standard axioms; `Long/Groups.lean` has no open statement. Part D: 41 open library statements |
| STEP-REST RP5 (corrected) | `force_secant_three`, `force_secant_three_uniform` | `Step/Rest/ForceSecant.lean` | PROVED (dot P), standard axioms |
| STEP-REST RP6 (parts), RP7 (conditional) | weighted dwell, component force, barrier, Duhamel, `edge_force_difference_of_relative` | `Step/Rest/{ForceDifference,WeightedDwell,ComponentForce,BootstrapAlgebra,BootstrapForceBound,Barrier,Duhamel}.lean` | PROVED (dot P), standard axioms |
| Step/Prices `relative_pair_comparison` | RP6 `relative_bootstrap`, RP7 `edge_force_difference`, RP9 | `Step/Rest/{RelativeDuhamel,BootstrapPrefix,RelativeBootstrap,RelativeAssembly}.lean`, `Step/Prices.lean`; definitions moved verbatim to `Step/Prices/Defs.lean`, `Step/Comparison/Defs.lean` | PROVED (dot P), standard axioms, statement unchanged. Part D: 38 open library statements |
| STEP-REST CP1-CP6 | `force_sub_field_eq_rows`, `remainder_identity`, `scaled_error_gronwall`, `exterior_split`, `internal_L2`, `exterior_rows_L2` | `Step/Rest/{Rows,LabelDuhamel,Remainder,ScaledError,Incident,RowL2}.lean` | PROVED (dot P), standard axioms |
| STEP-REST CP6b, CP7 | `column_packing_both`, `exterior_secant_all` | `Step/Rest/{ExteriorSecant,RowColumn,ExteriorComparison,Packing,ColumnDyadic,ColumnPacking,ExteriorAssembly}.lean` | PROVED (dot P), standard axioms; stronger than the blueprint (no column hypothesis) |
| STEP-REST CP8 | `lin_bound` | `Step/Rest/{InternalRows,InternalBudget,InternalDifference,SquareBudget,RemainderBudget,LinearBudget}.lean` | PROVED (dot P), standard axioms |
| STEP-REST CP9, CP10, `comparison_from_prices` | `absolute_work_bound_of_square`, `comparison_from_prices_assembly`, `comparison_from_prices` | `Step/Rest/{NearProjection,CentredDifference,RingSecant,OrderedRows,RingDifference,SmallDifference,WeightedNear,NearBudget,AbsoluteWork,ComparisonAssembly}.lean`, `Step/Comparison.lean` | PROVED (dot P), standard axioms; CP9 with the square-error budget as premise (blueprint correction). 32 open statements in Part D |
| STEP-REST GT1, GT3 | `large_components_tuning`, `neighbour_counts` | `Step/Rest/{CubeLength,ComponentFamily,ComponentEnumeration,ShapeEvent,LargeComponentBudget,LargeComponentStep,LargeComponents,NeighbourCounts}.lean` | PROVED (dot P), standard axioms |
| STEP-REST GT2, GT5, GT6 | `endpoint_speed_tail`, `endpoint_speed_tail_weighted`, `exterior_abs_row_integral_whole`, `small_component_work` | `Step/Rest/{StepTransfer,SpeedTailProduct,SpeedTail,ExteriorAbsRows,ExteriorAbsTest,SmallComponentWork}.lean` | PROVED (dot P), standard axioms; GT5 without a size restriction |
| STEP-REST GT4 (retained list) | `inverse_cube_row_omission_pregeometry`, `small_step_pregeometry` | `Step/Rest/{SmallComponentImpulse,PreGeometryPath,PreGeometry,InverseCubeMoment,InverseCubeProduct,PackedRowBudget,PreGeometryPacking,ReferenceBadLength,ReferenceStepTransfer,IntegratedRowSelection,RowOmissionSelect,InverseCubeOmission}.lean` | PROVED (dot P), standard axioms |
| STEP-REST GT8, GT7 (part) | `reference_contact_deletion_endpoint`, `price_pair_probability` | `Step/Rest/{PreGeometryRemoval,ReferenceContactCover,ReferenceContactCount,ReferenceContactDeletion,PricePairMesh,PricePairProbability}.lean` | PROVED (dot P), standard axioms |
| STEP-REST GT7 (moments, selection) | one- and two-pair moments, tuple selection, relative exterior budget | `Step/Rest/{ExteriorRelativeBudget,PriceBinGeometry,PriceLaunchTransfer,PriceTupleMoment,PriceTupleSelection,PriceMomentAlgebra,PriceCandidates,PriceActualKeys,PriceCandidateCount,PriceCandidateMoments,PriceActiveTuples,PriceAggregateMoments}.lean` | PROVED (dot P), standard axioms |
| STEP-REST GT7 | **`edge_price_test_pregeometry`** (hypothesis `SmallStepPreGeometry` on the retained list; both directions, three price clauses) | `Step/Rest/{EdgePriceTest,PriceCoverage,PriceDirection,PriceEdgeWitness,PriceKernelConstruction,PriceProductBudgets}.lean` | PROVED (dot P), standard axioms. Left for `geometric_step_tests`: assembly GT9 |
| STEP-REST GT9 | **`geometric_step_tests_assembly`** (same statement as the library theorem `geometric_step_tests`) | `Step/Rest/{SizeRemoval,InitialSelection,GeometrySelection,GeometricStepAssembly}.lean` | PROVED (dot P), standard axioms; `maxHeartbeats 800000` only on `geometry_selection`. **`geometric_step_tests`** closed in `Step/Comparison.lean`, statement unchanged. 27 open statements in Part D |
| STEP-REST SC0–SC4 | **`short_step_comparison`** (library statement); the Step section is complete | `Step/Rest/{ReferenceJointBadLength,ReferenceJointStepTransfer,ExteriorSquareTest,TotalError,RingRowPacking,ExteriorSquareTransfer,ShortStepAssembly}.lean`, `Step/Comparison.lean` | PROVED (dot P), standard axioms; statement unchanged; `maxHeartbeats` 400000 (`ExteriorSquareTransfer`) and 1200000 (`ShortStepAssembly`), local. 26 open statements in Part D |
| FINAL-PROOFS list A, FD2-FD4, FE3 | `gronwall_integral`, `abstract_stop_bound`, `small_N_constants`, `marginal_arith`, `kl_per_particle_arith`, `linear_core_residence_proof` | `Final/Proofs/Elementary.lean` | PROVED (dot W1), standard axioms; `linear_core_residence_proof` is the proof of the frozen `linear_core_residence` of `Setting/Law.lean`, connected at the end |
| FINAL-PROOFS FA1-FA3, FA6-FA8, FB1-FB4, FC1-FC3 | `likelihood_integral_formula`, `stopped_integral_inequality`, `entropy_likelihood_identity_assembly`, `entropy_to_marginals_assembly` and their lemmas | `Final/Proofs/{LikelihoodPrep,LikelihoodIntegral,StoppedIntegral,Entropy,Marginals}.lean` | PROVED (dot W1), standard axioms |
| FINAL-PROOFS FA9, FD1, FD5 (cores) | `likelihood_stop_removed_of_tests`, `expected_likelihood_bound_of_stop`, `repulsive_main_from_plan_of_stop` | `Final/Proofs/{LikelihoodStopCore,ConclusionCore}.lean` | PROVED (dot W1), standard axioms; conditional on the two open work tests |
| FINAL-PROOFS FA9, FD1, FD5, Final/Main | `likelihood_stop_removed`, `entropy_likelihood_identity`, `entropy_to_marginals`, `repulsive_main_from_plan` | `Final/Proofs/{LikelihoodStop,Conclusion}.lean`, `Final/Main.lean` | proof bodies complete (dot W1); the two entropy statements have standard axioms only; the first and the last still depend on the open `inner_primitive_comparison` (Restart/Assembly) and `large_work_test` (Blocks/Endgame) |
| LONG-PROOFS AF1, AF2, AC1, AC2 | `centre_normalization`, `tentpoint_time_interior`, `velocityWeight_ratio`, `group_chi_le` (`LongData`, `ObservationLower`, `groupChi` written out) | `Long/Affine/Lower.lean` | PROVED (haikuC36), standard axioms |
| LONG-PROOFS AC3-AC6 | `group_time_overlap`, `metricEnergy_nonneg`, `group_chi_frame_sum`, `group_kappa_sum` | `Long/Affine/{Overlap,Energy,Sums,Kappa}.lean` | PROVED (haikuC36), standard axioms |
| Long/Affine `group_cost_sum` | AC7 `group_cost_integral`, measurability and integrability of all summands | `Long/Affine/{Integrable,Cost}.lean`, `Long/Affine.lean` | PROVED (haikuC36), standard axioms, statement unchanged |
| LONG-PROOFS GB1, GB2, GB4, GB5 | `groupObservation_facts`, `integral_mem_closedBall`, `lintegral_dominated_sum`, `mean_gap_minimal` | `Long/Affine/Gap.lean` | PROVED (haikuC36), standard axioms |
| LONG-PROOFS GB3, WP1 | `gap_square_bound`, `slope_difference_gap` | `Long/Affine/{GapPath,Gap}.lean` | PROVED (haikuC36), standard axioms |
| LONG-PROOFS GB6 | `gap_observed_anchor_slope` | `Long/Affine/Gap.lean` | PROVED (haikuC36), standard axioms |
| LONG-PROOFS GB7 (tools) | `gap_square_diff`, `gap_square_bound_rev`, `gap_error_integral` | `Long/Affine/{Gap,GapGroup}.lean` | PROVED (haikuC36), standard axioms |
| LONG-PROOFS GB7, GB8 | `gap_group_slopes`, `gap_sup_integral` | `Long/Affine/GapGroup.lean` | PROVED (haikuC36), standard axioms |
| LONG G10 `group_gap_bound` | `group_gap_bound` | `Long/Affine.lean` | PROVED (haikuC36), standard axioms; statement unchanged |
| LONG-PROOFS WP4, WP7, AB3 | `incidence_sum_le`, `cube_root_combination`, `sum_rpow_two_thirds_le` | `Long/Affine/Width.lean` | PROVED (haikuC36), standard axioms |
| LONG-PROOFS WP2, WP3, WP5, WP6 | `group_time_row_width`, `centre_incident_width`, `det_time_row`, `plane_angle_volume` (and `assigned_frame_norm`) | `Long/Affine/Width.lean` | PROVED (haikuC36), standard axioms |
| LONG-PROOFS WP1, WP7 | **`group_width_price`** (library statement) | `Long/Affine/Price.lean`, `Long/Affine.lean` | PROVED (haikuC36), standard axioms; statement unchanged. 28 open statements in Part D |
| LONG-PROOFS AB1, AB2, AB4–AB6 | **`long_angle_bound`** (library statement) | `Long/Affine/{CostSum,Angle}.lean`, `Long/Affine.lean` | PROVED (haikuC36), standard axioms; statement unchanged; `maxHeartbeats 1000000` only on `scale_plane_bound`. 25 open statements in Part D |
| LONG-PROOFS PB1, PB2, PB3, PB5 | `vec_slope_change`, `endpoint_gradient_replacement`, `chain_induction_w` (chain of link directions, one integration at a time), `passage_direction_bound` | `Long/Affine/{Passage,Chain,PassageCost}.lean` | PROVED (haikuC36), standard axioms; PB2 `slope_switch_cost` in `SlopeSwitch.lean` (haikuC41); PB4 open |
| LONG-PROOFS EG1–EG14 | tent budget with occupation, splitting of the level budget, `excursionBudget_le_of_levelBudget`, `log_power_absorb`, scaled block bounds with the work bounds as input | `Long/End/{Occupation,Tent,Level,Prefix,Log,Scaling}.lean` | PROVED (dot W2), standard axioms |
| LONG-PROOFS (EG15) | `block_work_rescaled_of` (prefix input and the two work bounds as hypotheses) | `Long/End/Block.lean` | PROVED (dot W2), standard axioms |
| **`Long/Endgame.lean`** | `negative_from_occupation` (standard axioms), `prefix_input_from_occupation`, `block_work_rescaled` (sorryAx only through `long_passage_bound`, `growing_work_bound`, `removable_work_bound`) | | CLOSED (dot W2), statements unchanged; 22 open statements left in Part D |
| BLOCKS LG3 | `large_group_tail` | `Blocks/Launch/{Forest,Large}.lean` | PROVED (haikuC37), standard axioms; only the assembly LG8 left for `launch_group_test` |
| BLOCKS LG8, launch_group_test | `launch_group_test_assembly`, `launch_group_test` | `Blocks/Launch/{Tail,Batch,Assembly}.lean`, `Blocks/Selection.lean` | PROVED (haikuC37), standard axioms; union bound over grid assignments with `ball_exp_bound` in place of `ball_batch_tail`. 40 open statements in Part D |
| BLOCKS RG1-RG4 | `regular_displacement`, `block_scale_facts`, `occupation_from_ball_counts`, `far_row_from_ball_counts` | `Blocks/Regular/{Displacement,Scale,Occupation}.lean` | PROVED (haikuC37), standard axioms; `mixedImpulse`, `RegularOccupation` moved verbatim to `Blocks/Defs.lean` |
| BLOCKS RG5, `regular_block_geometry` | `regular_block_geometry` | `Blocks/Regular/Assembly.lean`, `Blocks/Selection.lean` | PROVED (haikuC37), standard axioms; `Blocks/Selection.lean` has no open statement left. 33 open statements in Part D |
| BLOCKS RC1 | `regular_groups_fast` | `Blocks/Regular/Fast.lean` | PROVED (haikuC37), standard axioms |
| BLOCKS RC2 | `projection_dwell_integral` | `Blocks/Dwell.lean` | PROVED (haikuC37), standard axioms |
| BLOCKS RC3 | `crossing_partner_count` | `Blocks/Partner.lean` | PROVED (haikuC37), standard axioms |
| BLOCKS RC5 | `pair_pass_impulse` | `Blocks/Dwell.lean` | PROVED (haikuC37), standard axioms; hypothesis `0 ≤ σ ≤ 1` added to the plan |
| BLOCKS RC7 | `exterior_from_crossing` | `Blocks/Exterior.lean` | PROVED (haikuC37), standard axioms; four hypotheses of RC8 added to the plan |
| BLOCKS RC6, RC8 | `pair_window_impulse`, `pair_window_work`, `impulse_bins_bound`, `work_bins_bound`, `crossing_partner_count_inactive`, **`regular_crossing`** (library statement) | `Blocks/{Pair,PairBins,PartnerInactive,CrossingScale,CrossingAssembly,Impulse}.lean` | PROVED (haikuC37), standard axioms; statement unchanged. 29 open statements in Part D |
| BLOCKS MI1, MI2, MI3, MI5 | `radialLog_size_bounds`, `velocityJ_bounds`, `mixed_scale_arith`, `mixed_endpoint_and_rows` | `Blocks/{MixedBounds,MixedScale,MixedEndpoint,MixedJumps}.lean` | PROVED (haikuC37), standard axioms. Blueprint MI3, MI4 corrected (no jump sum) |
| BLOCKS RS1–RS8, RS10 | scaling of force, paths, velocity equation, parameters, occupation, impulse and signed work (`hcov` added in RS8, RS10) | `Blocks/Scaling/*.lean` | PROVED (haikuC37), standard axioms; RS9 open |
| BLOCKS RS11, BA1 | `block_rescaling_of`, `block_absolute_and_score_of` (conclusions = the library statements; hypothesis: RS9, the rescaled score) | `Blocks/Scaling/Assembly.lean` | PROVED (haikuC37); first one on standard axioms, second one also uses the open `block_work_rescaled` chain. Remaining: RS9 (`ScoreSplit.lean`) |
| BLOCKS RS9 (parts) | SC1–SC9, SC15: time cut-off, smoothness, scaling formulas and derivative bounds of the rescaled score | `Blocks/Scaling/Score/{Regularity,Bounds}.lean` | PROVED (haikuC37), standard axioms |
| Blocks, import order | definitions and finished lemmas of `Rescale`, `Impulse`, `Endgame` moved verbatim to `Blocks/{RescaleDefs,ImpulseDefs,EndgameDefs}.lean` | | chief; all statements compared, unchanged |
| BLOCKS RC4 | `score_difference_bound` | `Blocks/Score.lean` | PROVED (haikuC37), standard axioms |
| RESTART-PROOFS ST5 | `shell_cost_bounds` | `Restart/Shell/Taylor/Cost.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS ST6 | `shell_kernel_taylor` | `Restart/Shell/Taylor/KernelTaylor.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS ST7 | `shell_row_terms_C2` | `Restart/Shell/Taylor/{RowConv,RowMean,RowC2}.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS GG1, GG2 | `shellGradient_measurable`, `shellPrimitive_centred` | `Restart/Shell/Taylor/{GradMeas,Centred}.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS ST8 | `shell_primitive_lipschitz` | `Restart/Shell/Taylor/{FlowLip,PairLip,PrimLip,PtLip,ShellLip}.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS ST9 | `shell_gradient_bound` | `Restart/Shell/Taylor/GradBound.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS ST10 | `shell_gradient_ae_slice` | `Restart/Shell/Taylor/SliceDiff.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS GG3 | `shellGradient_mean_zero` | `Restart/Shell/Taylor/MeanZero.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS ST11 split | TS1–TS8 (statements) | `harness/blueprint/lean/ShellTaylorSplit.lean` | written by the chief, compiles; in progress (haikuC38) |
| RESTART-PROOFS TS1, TS2, TS3, TS8 | `pair_taylor_algebra`, `flow_displacement`, `taylor_along`, `shellPrimitive_symm` | `Restart/Shell/Taylor/{LagDefs,LagAlgebra,FlowDisplacement,TaylorAlong,LagSymm}.lean` | PROVED (haikuC38), standard axioms |
| RESTART-PROOFS TS6, TS7 | `shellGradient_eq_integral`, `lag_cost_integral` | `Restart/Shell/Taylor/{LagFderiv,LagGrad,LagCost}.lean` | PROVED (haikuC38), standard axioms |
| RESTART TS4, TS5 | `lag_pair_remainder`, `lag_remainder` | `Restart/Shell/Taylor/{LagPair,LagRemainder}.lean` | PROVED (haikuC38), standard axioms; `maxHeartbeats 1600000` on `lag_pair_remainder` |
| RESTART ST11, ST12 | **`shell_taylor`** (library statement); `Restart/Shells.lean` has no open statement | `Restart/Shell/Taylor/{LagGradGood,ShellAe,ShellFDeriv,ShellAssembly}.lean`, `Restart/Shells.lean` | PROVED (haikuC38), standard axioms, statement unchanged. 20 open statements in Part D |
| RESTART CC1–CC3, CC5 | `exterior_impulse_sums`; `local_degree` with the count of omitted centres; `exterior_below_clip`, `clip_bounds`; also the spatial fibre of a reference contact, `contact_spatial_fibre` | `Restart/Rest/Coefficient/{ExteriorCap,ContactGeometry,ContactMass,ContactSelection,Degree,Exterior*}.lean` | PROVED (dot P), standard axioms; CC4 and the assembly in progress |
| RESTART RS1, RS3, RS4 | `impulse_norm_le`, `past_future_pair_mass`, `double_time_integral` | `Restart/Repeated/{Impulse,PairLayer,PairMass}.lean` | PROVED (haikuC42), standard axioms; RS5, RS6 and `repeated_source_mass` next |
| RESTART CP1–CP8 | **`canonical_primitive_test`** (library statement) | `Restart/Rest/Canonical/*.lean`, `Restart/Assembly.lean` | PROVED (dot P), standard axioms, statement unchanged; local `maxHeartbeats` 500000 (`RowsCore`, `Rows`), 1000000 (`Moments`, `Assembly`). 21 open statements in Part D |
| RESTART-PROOFS GG4, GG5 (L5) | `shell_gradient_gram_bounds`, **`shell_gradient_gram`** (library statement) | `Restart/Shell/Taylor/{GramBounds,GramAssembly}.lean`, `Restart/Variations.lean` | PROVED (haikuC38), standard axioms; statement unchanged |
| RESTART-PROOFS SC1, SC2, GG0 | `shell_scale_facts`, `shell_ell_range`, `shellVisit_symm` | `Restart/Shell/{Scales,Symm}.lean` | PROVED (haikuC38), standard axioms |
| STRESS-REST G8 | `radial_remainder_budget` | `Stress/Rest/Growing/Remainder.lean` | PROVED (haikuC39), standard axioms |
| STRESS-REST G2(a), G2(b) | `dyadic_amp_sum`, `shell_slow_bound` | `Stress/Rest/Growing/{ImpulseSeries,ImpulseShell}.lean` | PROVED (haikuC39), standard axioms; tails and assembly of G2 open |
| STRESS-REST G2 | `full_impulse_bound` | `Stress/Rest/Growing/ImpulseAssembly.lean` | PROVED (haikuC39), standard axioms |
| STRESS-REST R6 | `absorb_removal` | `Stress/Rest/Removable/Absorb.lean` | PROVED (haikuC39), standard axioms |
| STRESS-REST R1 | `bump_packing` | `Stress/Rest/Removable/Packing.lean` | PROVED (haikuC39), standard axioms |
| STRESS-REST R4 | `removal_jump_count` | `Stress/Rest/Removable/{JumpGeom,JumpCount}.lean` | PROVED (haikuC39), standard axioms; removal times in `[0,T]` added as hypothesis |
| STRESS-REST R2 | `removable_slice_score` | `Stress/Rest/Removable/{SliceScore,AffineBump,Slice,BumpDecay,VelNorm,SliceFlow,SliceBound}.lean` | PROVED (haikuC39), standard axioms |
| STRESS-REST G11 | `growing_work_budget_form_of` (G9 as hypothesis) | `Stress/Rest/Growing/{PairPieces,KDerivInt,MemberSplit,BudgetForm}.lean` | PROVED (haikuC40), standard axioms |
| STRESS-REST G12 | `growing_work_bound_of`: `growing_work_bound` with G9 as only hypothesis | `Stress/Rest/Growing/Assembly.lean` | PROVED (haikuC40), standard axioms. The library statement closes as soon as G9 `growing_transition_budget` (dot W1) is in |
| STRESS-REST R5 | `removed_value_budget_nominal` (nominal length `Tn ≥ p.T`), `removed_value_budget` | `Stress/Rest/Removable/{BumpFlow,PairFTC,RemovedValue,RemovalGrad,RemovalSum,RemovalMeas,RemovalExchange,RemovedBudget}.lean` | PROVED (haikuC40), standard axioms; `maxHeartbeats 1000000` only on `bumpTraj_ac` |
| STRESS-REST R7 | `removable_work_bound_of` (R3 as hypothesis) | `Stress/Rest/Removable/Assembly.lean` | PROVED (haikuC40), standard axioms |
| STRESS-REST R3 | RS1–RS28, RS30–RS32: `gated_budget_form`, `removable_budget_form_nominal` (only hypothesis: `JumpTransition`) | `Stress/Rest/Removable/{GatedDefs,Packed,Pieces,LocalBudgets,PairBump,GatedPair,GatedJump,GatedBudget,RemovableBudget}.lean`; `radial_remainder_of_pointwise` split off in `Growing/Remainder.lean` (old statement unchanged) | PROVED (haikuC40), standard axioms; `maxHeartbeats 400000` on `velGrad_subSum_eq`; RS33 waits for `jump_transition` (RS29, dot W1) |
| STRESS-REST RS29 (parts) | coarea for bounded measurable weights, formula with finitely many gates | `Stress/Rest/Removable/{TransitionMeasurable,TransitionGateFTC}.lean` | PROVED (dot W1), standard axioms; `jump_transition` in progress |
| STRESS-REST G9, **`growing_work_bound`** | `growing_transition_budget`; library statement `growing_work_bound` (unchanged) | `Stress/Rest/Growing/Transition*.lean`, `Stress/Work.lean` | PROVED (dot W1), standard axioms; local `maxHeartbeats` up to 3000000 in `Transition.lean`, 2000000 in `TransitionPair.lean`, 1500000 in `TransitionFrozen.lean`. 19 open statements in Part D |
| Fast section, axiom audit | `transition_correction_bound`, `stress_action_bound`, `stress_three_budgets`, `stress_continuation`, `fast_impact_budget`, `fast_passage_bound` | | standard axioms only after the rebuild (checked by dot P and by the chief) |
