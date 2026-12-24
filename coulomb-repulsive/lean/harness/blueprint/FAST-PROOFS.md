# FAST-PROOFS: proofs of the 12 frozen statements of `Fast/Metric.lean` and `Fast/Passages.lean`

Companion of `harness/blueprint/lean/FastProofs.lean` (85 statements with `sorry`, compiles, namespace
`RepulsiveChaos.FastProofs`, imports `RepulsiveChaos.Fast.Passages`). Sources: `Coulomb-repulsive.tex` (`lem:metric`,
`IV:lem:fast`), `FAST.md`, `BLOCKING-D2b.md` D36. Sizes are in Lean lines; every lemma is below 150 (RISK = 110-145).
All constants `∃ C` come before the data (`n d p a P H s rho c`); they depend only on `d`, `D`, `Delta`, `sigma`, `B`.

## 0. Truth check of the 12 frozen statements (no counterexample found; one STATEMENT_ISSUE, two interface gaps)

1. `softmax_test_facts`: TRUE for all `u > 0`, `R > 0`, `d >= 1` (there is no parameter `m`; `n = 0,1` do not occur). The cost
   `a(xi) = max_{z in closedBall} (<xi,z> - phi z)` is attained (compact ball) and Lipschitz in `xi`; the integrand is continuous
   and positive on `closedBall 0 1`, which has positive volume (`hd : 1 <= d`). `u log Z` is `C^infty` (see M1.5 trick), convex (Holder), `‖grad‖ <= 1` (mean of points of the
   unit ball), Hessian = variance/`u` `<= ‖h‖²/u` bounded. The ball is closed, so the integral is over a compact set: no issue.
2. `convex_gap_metric`: TRUE. The exceptional null set is independent of `xi` (`Z` and `phi ∘ Z` differentiable a.e.), `(phi ∘ Z)' = <zeta, Z'>`
   for EVERY support slope `zeta`; `D_xi <= 4R` on the ball gives a dyadic scale `j < metricScaleCount`. `T = 0`, `a = b` trivial. The
   second conjunct needs no measurability (lintegral). `C = C(d)`.
3. `marked_metric_bound`: TRUE for `N >= N0(D)` (ball radius `N^(4D+6)` vs `18 N^(3D+2)`). `n = 0`: centre `0`, empty sums. `n = 1`:
   `metricChord i i = 0` since `h = 0`. For `i ≠ j`, `‖W‖ <= 3` gives `psi = 1`; `markedWeight * r² = scaledStress`; each unordered pair is
   counted twice (factor 2); `chi <= e^3 omega` along the chord. Needs `stressJ < ⊤` (present).
4. `trim_frame_budget`: TRUE (`C = 1` suffices for `N >= N0(D)`). At most `4 N^(2D)` retained excursions per pair (Lipschitz count), far-frame cost per
   excursion `<= 2 C3 (1+R)^2 e^{N^D - R}`. NOTE: only for `select = True`; `fast_passage_bound` needs it for the selection `fast ∧ good`:
   add the interface lemma `trim_frame_budget_select` (M5.7, same proof).
5. `active_duration_finite`: TRUE (disjoint interiors, at most one non-zero term, `<= ofReal (H s)`).
6. `fast_ranks`: TRUE. Constant in (1): `C = sqrt 32` works (`ell m r² <= 32 c`, `c <= 1`). (1),(2) have an ABSOLUTE constant, (3) depends on `D`
   (`k <= N^D`). Interface gap: `fast_exterior_discard` and `fast_speed_geometry` quantify `C` before `D`, so (1),(2) must be proved
   separately as `fast_ranks_core` (P1.7) and `fast_ranks` is then `core + fast_ranks_sq` (P1.8). Use `fast_ranks_core` in `fast_exterior_discard`.
7. `fast_exterior_discard`: TRUE (`C` absolute): per bad edge `ℓ(dir + affine) <= C0 ℓ`, `1 < c⁻¹ d ∫(|f_i|+|f_j|)/H²`, swap, rank (2).
8. `fast_speed_geometry`: TRUE with `C = 17/8`, `c = min 1 (1/(8 C1))`, `C1` from `fast_osc_bound` (note `σ <= 1/2` is used only in `relative_internal_accel_le`,
   `dimForce <= λ r^(1-σ) <= λ` for `r <= 1`).
9. `impact_geometry`: TRUE with `6C <= 12C`. Junk values of `deriv`: `fastDirection` is AC on `e` and differentiable a.e., the end points are a null set; the
   statement integrates `‖deriv‖` over `Icc e.1 e.2`, the integral is genuine only if the function is integrable (P4.3 proves it: otherwise the
   Bochner integral would be `0` and the inequality could fail). The set whose `sSup` defines `impactParameter` is bounded (continuity on a compact set), so no `sSup ∅/unbounded = 0` junk.
10. `weighted_triple_tensor`: TRUE with constant `sqrt 48 <= 12` (checked `m = 0,1,2`; `L = 0` trivial).
11./12. `fast_impact_budget`, `fast_passage_bound`: no counterexample, but STATEMENT_ISSUE (provability): unlike `marked_metric_bound`, `cube_plane_bound`,
   `stress_line_*`, they have NO hypothesis `stressJ p a s < ⊤`. If `stressJ = ⊤` then `stressJReal = 0` (RHS `= 0`) while the LHS may be positive, so the statements are true only
   because finiteness is a theorem (`stress_action_bound`, `Stress/Correction.lean`, itself an open frozen statement); any proof needs `cube_plane_bound`,
   `marked_metric_bound`, `stress_three_budgets` which need finiteness (the last one also has no hypothesis: same remark). Recommended (taken in the blueprint): add
   `stressJ p a s < ⊤` to both (`fast_impact_budget_finite`, `fast_passage_bound_finite`; same one-line change for `stress_three_budgets`). The consumers
   (D13 continuation, G13) have finiteness at the moment of use (D36 item 6), so nothing is lost; this also avoids a possible circularity with `stress_action_bound`.
Other points asked: closed ball and softmax regularity are fine as above; measurability of the level sums is NOT needed for these 12 statements (`∑'` in `ℝ≥0∞` over `ℝ × ℝ`; the non-zero
terms are countable by disjointness; measurability in `rho` is only needed by D2 consumers); `localCountM` is continuous on `[0,H s]` (P1.5) and the rank constant is as in item 6.

## 1. Order for the writers (dependencies)

* Layer 0 (independent, no Fast dependency): A1-A3 (same as `STRESS-CHORD.md` A1/A2, write once in a shared module), P1.4 `rank_sum_bounds`, P4.1, P4.2, P4.5, P5.1, P5.2, M4.4-M4.7, P7.5, P7.6.
* Metric chain (writer 1): M1.1-M1.7 -> `softmax_test_facts`; M2.1-M2.6 -> M3.1-M3.4 -> `convex_gap_metric`; then M4 -> `marked_metric_bound`.
* Passages P1-P5 (writer 2): P1.1-P1.8, P2 -> `fast_exterior_discard`, P3 -> `fast_speed_geometry`, P4 -> `impact_geometry`, P5 -> `weighted_triple_tensor`; M5 -> `trim_frame_budget`.
* Layer 2 (writer 3, after P1-P5): P6.x -> `fast_impact_budget_finite`; P7.x -> `fast_passage_bound_finite` (needs `marked_metric_bound`, `convex_gap_metric`, `trim_frame_budget_select`, `impact_geometry`).
* Anything Infra/Stress already proves must be used: `deep_excursion_disjoint`, `supportSlopes_compact`, `rankOne_sine`, `transverse_tensor_bound`, `finiteDim_pair_variance`,
  `grid_translation_mass`, `chord_slack`, `action_facts`, `integral_scale_div`, `stress_chord_first`. The six open statements of `Infra/Convex` are not needed here. `cube_plane_bound`, `stress_three_budgets` are open frozen statements of `Stress/Pressure.lean` (used as black boxes in P6).

## 2. Lemmas (name, size, proof in a few lines, names to `#check`)

### Part A (generic AC; may be taken from `STRESS-CHORD.md` A1/A2 instead)
* `ac_of_Icc_integral_repr` 60: `‖g x - g y‖ <= |G x - G y|`, `G = ∫‖γ‖`; `AbsolutelyContinuousOnInterval`, `absolutelyContinuousOnInterval_iff`.
* `hasDerivAt_ae_of_Icc_integral_repr` 50: `IntervalIntegrable.ae_hasDerivAt_integral`; `Icc`/interval integral equality.
* `ac_sq_increment` 80: `g b - g a = ∫ deriv g` (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` or similar: `#check`), Cauchy-Schwarz in `ℝ≥0∞` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`, p = q = 2).

### Part M1 (softmax; `softmax_test_facts`)
* `supportingCost_spec` 50: `IsCompact.exists_isMaxOn`, `sSup` = max (`IsGreatest.csSup_eq`).
* `supportingCost_convex_lipschitz` 70: sup of affine functions, `ConvexOn.sup`/`convexOn_iSup`-type lemma or direct; Lipschitz by `LipschitzWith.of_le_add`.
* `supportGap_facts` 70: `0 <= gap`, `gap <= 4R` (1-Lipschitz twice), `= 0` at slopes, convex.
* `softmax_weight_facts` 60: continuity from M1.2; `Continuous.integrableOn_compact`, `setIntegral_pos_iff_support_of_nonneg_ae`/`integral_pos_iff_support_of_nonneg`; `Metric.closedBall` volume positive (`Metric.measure_closedBall_pos`).
* `softmax_contDiff` 100: `ContDiff.parametric_integral` needs a jointly smooth integrand: split `exp((<xi,z> - a(xi))/u) = exp(-a(xi)/u) exp(<xi,z>/u)`, put the continuous weight into `volume.withDensity`
  (finite measure on the ball), `integral_withDensity_eq_integral_smul`; then `Real.contDiff_log` composed with `Z > 0`. RISK (instance/measure plumbing).
* `softmax_derivs` 130 (RISK; split into gradient 65 + Hessian 65): `hasFDerivAt_integral_of_dominated_of_fderiv_le` twice, quotient rule; `quad = ⟪fderiv (gradient f) z h, h⟫` via `gradient`/`toDual`.
* `softmax_convexLip_hessian` 90: `Var >= 0` (`integral_sq_le`-type, or Holder `integral_mul_le_Lp_mul_Lq_of_nonneg`), `‖mean‖ <= 1`, `Var <= ‖h‖²` (`‖xi‖ <= 1`). Assembly `softmax_test_facts` 30.

### Part M2/M3 (`convex_gap_metric`)
* `levelSet_facts` 130 (RISK; split convex+compact 40 / slopes+volume>0 50 / contraction scaling 40): `Measure.addHaar_image_homothety`, `Convex.add`, `IsCompact`, `MeasureTheory.Measure.addHaar_smul`.
* `softmax_mass_lower` 140 (RISK; split layer-cake 70 / mass bound 70): `∫_{B1} w <= C_d |C_u|` via `C_{(j+1)u} \ C_{ju}`, `|C_{(j+1)u}| <= (j+1)^d |C_u|` (M2.1), `w >= e^-1` on `C_u`.
* `variance_two_cluster` 70: `Var f = 1/2 ∬ (f ω - f ω')²` (`integral_prod`), restrict to `K1 × K2`.
* `softmax_variance_lower` 120: contract `C_u` by 1/4 towards two extreme points in direction `h` (`levelSet_facts`), masses via M2.2, M2.3, separation `<xi - zeta, h>/2`.
* `energy_ge_slope_gap` 100: `dyadic_scale_exists` (50, `Nat.ceil`, `Real.log`), `quad = Var/u` (M1.6), nonnegativity of the other scales (M1.7).
* `convex_comp_hasDerivAt` 50, `curve_ae_differentiable` 80 (`LipschitzWith.comp_absolutelyContinuousOnInterval`; check the name), `gapMetric_deriv_bound` 100 (`HasDerivAt.sqrt`, M2.5), `gapMetric_ac` 60,
  assembly `convex_gap_metric` 60 (second conjunct: `ac_sq_increment` applied to `gapMetric ∘ Z`, derivative bound a.e.).

### Part M4/M5 (`marked_metric_bound`, `trim_frame_budget`)
* `marked_ball_membership` 90, `metricScaleCount_le` 50, `softmax_frameTests_valid` 30, `metricEnergy_smul` 40 (`quad` is quadratic: `map_smul`), `marked_pair_identity` 110 (RISK, `spaceTimeVector`, `projection` linear),
  `velocityWeight_chord_ge` 40 (`Real.sqrt` Lipschitz), `stressPsi_eq_one` 15 (`smoothSwitch`, `‖w‖-10 <= 0`), `marked_density_le` 130 (RISK: kinetic exact, two ordered pairs, `e^3`; split pair part 80/ assembly 50),
  `marked_integral_le` 100 (`action_facts`, `ofReal_integral_eq_lintegral_ofReal`, `le_stressJ` from `sSup`), assembly of `marked_metric_bound` 40.
* `lipschitz_deep_excursion_card` 90 (`deep_excursion_disjoint`; each excursion has length `>= ρ/L`; measure of disjoint union inside `Ioo 0 T`, mirror of `deep_excursion_family_card`),
  `scaledR_lipschitz` 70 (`pos_ode`, mean value inequality `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`; `‖relV‖ <= 2N^D`), `retained_card_le` 60 (`Set.Finite` via a finset bound),
  `frame_tail_sum` 100 and `frame_weight_sum` 70 (lattice points in shells: `Nat.card` of `{b : Fin 3 → ℤ | m <= ‖b‖ < m+1} <= C (m+1)²`; the same file as the tail), `excursionAffine_trim` 80,
  `trim_frame_budget_select` 110 (`ENNReal.tsum_add`, finite support, `Set.ncard`), and `trim_frame_budget` 20 (select = True).

### Part P1-P5 (Passages)
* `retained_interior_unique` 25, `active_duration_cases` 50 (`tsum_eq_single`; gives `active_duration_finite` 20), `active_duration_symm` 40, `rank_sum_bounds` 120 (RISK: sort `x` by `Finset.sort`/`Tuple.sort`, `Finset.sum_range_succ`, `Real.add_one_le_exp`/harmonic bound `harmonic_le_one_add_log`),
  `localCountM_facts` 60, `fast_rank_threshold` 130 (RISK; two-sided pigeonhole 60 + localCountM lower bound 70),
  `fast_ranks_core` 50, `fast_ranks_sq` 50 (`k <= N^D`, `Real.log_pow`).
* `excursion_cost_le` 60 (`crossNorm <= 1` on unit vectors, `frame_weight_sum`, `‖∇φ‖ <= 1`), `retained_tsum_swap` 110 (RISK: `lintegral_tsum` on the countable support; the support of `e ↦ …` is countable
  because the interiors are disjoint (`Set.PairwiseDisjoint.countable_of_isOpen`, check name); `lintegral_indicator`), `bad_excursion_count_le` 50, assembly `fast_exterior_discard` 80 (ordered pair sum, `fast_ranks_core(2)`, `integral_scale_div`).
* `scaledW_integral_repr` 70 (`vel_ode`, `integral_scale_div`), `relative_internal_accel_le` 140 (RISK; Coulomb-field Lipschitz 70 + near 40 + sum 30; `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on the segment),
  `fast_osc_bound` 80, `speed_geometry_of_osc` 120 (RISK; depth/mean-value 70 + algebra 50), assembly `fast_speed_geometry` 40 (choose `c = min 1 (1/(8 C1))`).
* `crossNorm_facts` 70, `sine_triangle` 70 (`rankOne_sine` gives `‖u⊗u - w⊗w‖_op = sineAngle`; triangle inequality of the operator norm, uses the attained `u` of the second conjunct),
  `fastDirection_regular` 120 (RISK: AC of `W/‖W‖` away from `0`; integrability; `ae_hasDerivAt`), `impact_function_ac` 120 (RISK; `deriv` junk only on a null set),
  `sup_le_avg_add_variation` 60, `excursionDirection_le` 70, `min_radius_le_impact` 100, `crossNorm_relX_integrable` 30, assembly `impact_geometry` 60 (arithmetic `5C + 6 <= 12C`).
* `mixedTrace_mono` 90 (`Matrix.PosSemidef`, `trace_mul_nonneg`-type lemma `Matrix.PosSemidef.trace_mul_nonneg`? `#check`), `weighted_tensor_loewner` 120 (RISK; first inequality 80 using `finiteDim_pair_variance` entrywise, second 40),
  assembly `weighted_triple_tensor` 110 (reduce to `transverse_tensor_bound` on index type `Fin m × Fin m × Fin m`, `v = sqrt q_ij W_ij`, `n = y_il/‖y_il‖` (terms with `y = 0` vanish), `a = q_ij ‖y_il‖²`, then `mixedTrace_mono`;
  `sqrt 6 sqrt 8 = sqrt 48 <= 12`; the `i = l` terms have `y = 0`).

### Part P6 (`fast_impact_budget`)
* `omega_deriv_le` 130 (RISK), `impact_excursion_bound` 40, `impact_cross_budget` 110 (RISK; swap + change of variables + `budgetT/budgetW` split), `omega_exterior_budget` 80, `activeGood_le` 20, `omega_near_budget` 100, `omega_fastsource_budget` 90,
  `triple_term_le` 60, `shell_force_bound` 70, `triple_cube_bound` 80 (`weighted_triple_tensor` on the cube labels `Finset` -> `Fin m` by `Finset.equivFin`), `shell_triple_budget` 140 (RISK; split: pointwise
  common-cube probability via `grid_translation_mass` 60, `cube_plane_bound` + dyadic sum 80), `forceDirPart_cover` 40, assembly `fast_impact_budget_finite` 100 (uses `stress_three_budgets`, `fast_ranks_core/sq`).

### Part P7 (`fast_passage_bound`)
* `frameZ_integral_repr` 60 (FTC `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `x` is `C^1`), `levelBudget_split` 40, `exterior_discard_final` 50, `excursion_velocity_osc` 120 (RISK; Cauchy-Schwarz on `∑(1+r)^-2`),
  `velocityWeight_shift` 20, `slope_gap_at_min` 50, `gap_sup_bound` 90, `affine_frame_le` 130 (RISK; `chord_slack`, `rankOne_sine`; split 70+60), `affine_excursion_le` 140 (RISK; split weight comparison 60 + slope per frame 80),
  `affine_kinetic_budget` 120 (RISK; swap, rank (2), `marked_metric_bound`), assembly `fast_passage_bound_finite` 90 (`trim_frame_budget_select` to pass to `trimFrames`, `levelBudget_split`, `fast_exterior_discard`).

Total: roughly 6800 Lean lines; Metric chain about 2300, M4/M5 1300, Passages 1800, P6/P7 1400.

## 3. Quantifier order and other checks
* Every `∃ C` precedes `∀ {n d}`. In `shell_triple_budget` `C, A` depend on `D` (via `fast_ranks_sq`) and are introduced after `∀ D`; the other constants are absolute, or depend on `D` (listed).
* `fast_ranks_core` and `fast_exterior_discard`, `fast_speed_geometry` have absolute constants; `fast_ranks` has `C = C(D)`.
* Edge cases built into the statements: `n = 0,1`, `d ∈ {1,2}` (`d = 0` never needed), `s = 0` (`H*s = 0`, all intervals degenerate), `i = j` terms (`markedWeight = ell`, `metricChord i i = 0`), and `H = 1` (`ell = λ`).

## Decision of the chief on section 0, items 11 and 12 (2026-12-24)

The frozen statements `fast_impact_budget`, `fast_passage_bound`, `stress_three_budgets` stay as they are. They have the hypotheses
`fixedStressParams`, `N₀ ≤ p.N`, `StressData`, `s ∈ Icc 0 p.T` of `stress_action_bound`, which lies upstream (`Stress/Correction.lean`,
imported by `Stress/Pressure.lean`, proof independent of the pressure bounds) and gives `stressJ p a s < ⊤`. So: prove the versions
`_finite` of this blueprint, then the frozen ones by one application of `stress_action_bound` and the maximum of the two `N₀`.

## Corrections (2026-12-24, found by dot P)

1. P6.8 `shell_force_bound`: hypothesis `0 ≤ p.sigma` added (false for `σ = -1`, `λ = H = 1`, `N = 4`, `r = 1/2`). It is part of `StressParams.Valid`.
2. P1.2 `active_duration_cases`: the first clause was `∀ e, ¬ ActiveAt e → duration = 0`; now `(¬ ∃ e, ActiveAt e) → duration = 0`.

## Correction 2026-12-24 (dot P): M5.6 `excursionAffine_trim`

The endpoints must lie in the physical interval: `e.1/H, e.2/H ∈ Icc 0 p.T` added (the speed bound `‖V_i‖ ≤ N^D` holds only there). Every retained excursion satisfies this, since `DeepExcursion` is on `[0, H s]` and `s ≤ T`; M5.7 and the frozen `trim_frame_budget` do not change.
