# FINAL-PROOFS — the 4 open theorems of `Final/Main.lean`, the headline theorems of `Setting/Law.lean`, and the dependency graph of Part D

File: `harness/blueprint/lean/FinalProofs.lean` (`import RepulsiveChaos.Final.Main`, namespace `RepulsiveChaos.FinalProofs`, 29 statements; compiles with 27 `sorry` warnings and no error: the two others, `repulsive_main_extended_from_plan` and `repulsive_main_from_extended`, are one-line derivations from the library `repulsive_main_from_plan` and carry no `sorry` of their own; `prec.py` clean).
A compiled `isDefEq` check confirms that the assemblies restate EXACTLY the library theorems: `likelihood_stop_removed`, `entropy_likelihood_identity`, `entropy_to_marginals`, `repulsive_main_from_plan`, `repulsive_main_extended`, `repulsive_main`, `repulsive_example`, `linear_core_residence`.
Paper: tex l.115-135 (example), the proof of `I:result` (sec. 1-2, stopping argument), l.543-780 and 1068-1423 for the pieces already planned.

## 0. Truth check (done first)

**No STATEMENT_ISSUE.**  All four statements of `Final/Main.lean` are true and usable; points checked:

1. **`likelihood_stop_removed`** (the only analytic one).  Plan (FINAL.md): `L(t) = ∫_0^t rate`, `rate = scoreSum(core) + bias`, `|bias| ≤ B0` (F4), `scoreSum core = scoreSum near + scoreSum (core - near)` (FA1), exterior bound from `exterior_integral` (proved; coefficient `Cext` INDEPENDENT of `B`, with the term `Cext ∫ envelope = Cext(T p + ∫ L⁺)`), near part from `inner_primitive_comparison` (+ the size bound `largeLabels ≤ C_i p`) and `large_work_test` at mesh nodes, interpolation between nodes with the Lipschitz bound `|L t - L s| ≤ L0 N³|t-s|` and `stop_grid` (spacing `N⁻⁴`, `card ≤ N⁵`).
   Gronwall gives `|L| ≤ A p`, `A = (3+Cext T)(1+Cext T)e^{Cext T}` which does NOT depend on `B`; choose `B := A+1`; the stop argument (`abstract_stop_bound`, FA5) shows `stopTime = T`, so the bound holds on the whole `[0,T]`; `likelihoodBad` with `C ≥ A` is contained in the exceptional set.  This is the order the paper needs and it is acyclic: `B` is chosen after `A` but before `C_B, c_B, N₀` (which depend on `B`).
   Order of the tuning: `inner_primitive_comparison` returns `∃ tuning` BEFORE `∀ B`; `large_work_test` takes an arbitrary valid tuning and `(B, Csize, meshPower)` before `∃ C c γ`: `Csize := C_i` (the size constant of `inner_primitive_comparison` at `B`); consistent.  The cutoff `χ` is fixed first and is the same in the three tests.
   Measurability of `likelihoodBad` (the statement asks for it): follows from continuity in `t` of `likelihood · Z` (`stop_likelihood_regular`) and a rational dense subset (FA7); no hypothesis is missing.
   **Integrability bookkeeping** (FA2/FA6): the FTC for `likelihood` needs the near and exterior sums integrable on `[0,t]`; the exterior one is given by `exterior_integral` for all `t ≤ τ`; the near one is given by `inner_primitive_comparison` ONLY at mesh nodes, so the interpolation uses the Lipschitz bound of FA3, not integrability at intermediate `t`.  This is why FA3 exists.
2. **`entropy_likelihood_identity`**: true for all `N ≥ 1`, `t ∈ [0,T]`; the integrability is by the polynomial bound `|L| ≤ B N core⁻² t` (F4, item 4).  `klDiv` equals `ofReal ∫ llr` for probability measures with `particleLaw ≪ productLaw f t N` (the ratio density is strictly positive after modification on the null set `goodInitial ᶜ`: FB2).
3. **`entropy_to_marginals`**: true including `N = 1`, `m = 1`; the exchangeable form `klDiv_marginal_mul_le` of Part A with `n := N / m` gives exactly the statement `ofReal ((N/m:ℕ):ℝ) * KL_m ≤ KL_N`.  Pinsker of Part A is for Mathlib's `tvDist` (twice the paper's), whence the `/2`: `(tv/2)² ≤ KL/2 ≤ KL`.
4. **`repulsive_main_from_plan`**: true; constants `C c` before `f` and `N`.  The small-`N` range (`1 ≤ N < N₀`) is handled by enlarging `C` (FD2): the likelihood bound `|L| ≤ B N core⁻² T` (F4) keeps the entropy `≤ B T N₀^{7/3} ≤ C p`, and `C e^{-c p} ≥ 1` for `p ≤ N₀`.  `N = 1`: `particleLaw` and `productLaw f t 1` are probability measures, `marginal` with `m = 1`; covered.
5. **Headline theorems of `Setting/Law.lean`.**  `repulsive_main_extended` is word for word `repulsive_main_from_plan` (checked by `isDefEq`); `repulsive_main` (σ ≤ δ/1000) follows from it because `δ/1000 < δ/2`.  Both are `exact`-derivations (FE1, FE2 in the Lean file).  `repulsive_example` and `linear_core_residence` do not depend on `Final/`.
6. **`ρ_t ∈ C^{1,α}` and the data class (chief's question).**  `RepulsiveData` (Setting/Basic.lean) does NOT contain `ρ_t ∈ C^{1,α}` as a separate field; it is DERIVABLE from `smooth` (`C⁴`) and `density_derivatives` (exponential decay of the derivatives of orders `≤ 3`): `‖D^j ρ_t‖ ≤ ∫ ‖D^j f_t‖ dv ≤ C ∫ e^{-c(|x|+|v|)} dv ≤ C'` for `j ≤ 3`, uniformly in `x` and `t` in the padded window, so `ρ_t ∈ C^{3}_b ⊂ C^{1,α}` for all `α`, with a constant depending only on `(Cdata, cdata)`.  The bounds `field_score_derivatives` on `E f t` for `j = 2,3` are, as stated, bounds of `iteratedFDeriv` WITHOUT differentiability (junk-value statements, see RESTART-PROOFS item 3), so `field_contDiff_two` (hence `E f t ∈ C²` with bounded `D²E`; route `kernelConv_C2_holder` of Part A, which needs exactly `ρ_t ∈ C^{1,α}`) is a real lemma to be written, as the chief decided: it should be proved FIRST, from the derivation above.  Nothing is missing for the use in `Final/`: `Final/` only uses `RepulsiveData` through the proved F3/F4 and through the open theorems upstream.
   The statement `repulsive_example` needs this derivation in the other direction: the example solution must satisfy the `E`-bounds with `j ≤ 3` (FE6).
7. **`repulsive_example`**: true, as claimed in the paper (l.121-127), but it is the only theorem of `Setting/Law` with a large proof (FE6: propagation of the `C⁴` regularity, bounds of the flow derivatives of orders `1`-`4`, exponential tails for `|t|` small); Part A gives the classical global solution for the short datum (`exists_vpSolution_of_isShortDatum`, `ω = 1`), only `C¹` in `(t,z)`.  Non-stationarity: if `f t = f 0` on `(0,T]` then `E_0(x) = -x` (sign of the repulsive convention) contradicts the boundedness of `E_0`.
8. `k ≥ 2`, `n = 0`: no such parameter in `Final/`; `N ≥ 1` in `repulsive_main`, `N ≥ 2` only inside the tests (small `N` handled by FD2).

## 1. Order for the writers
A. `FA4` `gronwall_integral`, `FA5` `abstract_stop_bound`, `FD3` `marginal_arith`, `FD4` `kl_per_particle_arith`, `FD2` `small_N_constants`, `FE3` `linear_core_residence_proof` (all elementary real analysis).
B. `FA8`, `FA1`, `FA3`, `FA7`, `FA2` (needs F4 `likelihood_identity`, `HasDerivAt`, FA1), `FA6` [R], `FA9` assembly (needs the open `inner_primitive_comparison`, `large_work_test`).
C. `FB1`, `FB2` [R], `FB3`, `FB4` (`entropy_likelihood_identity`); `FC1`, `FC2`, `FC3` (`entropy_to_marginals`).
D. `FD1` (`expected_likelihood_bound`), `FD5` (`repulsive_main_from_plan`).
E. `FE1`, `FE2` (done), then the example: `FE4`, `FE5`, `FE6` [R, 600-800 lines], `FE7`, `FE8`.

## 2. Lemma list with sizes and constant order
| lemma | size | note |
|---|---|---|
| `scoreSum_core_split` (FA1) | 40 | bounded measurable kernels |
| `likelihood_integral_formula` (FA2) | 110 [R] | FTC with integrability bookkeeping |
| `likelihood_lipschitz` (FA3) | 40 | `likelihoodRate_norm_le` |
| `gronwall_integral` (FA4) | 50 | check Mathlib `gronwallBound` first |
| `abstract_stop_bound` (FA5) | 60 | deterministic |
| `stopped_integral_inequality` (FA6) | 100 [R] | combines the tests; `a = 3 + Cext T` |
| `likelihoodBad_measurable` (FA7), `transportsReference_exists` (FA8) | 40, 10 | |
| `likelihood_stop_removed_assembly` (FA9) | 80 | constants chain below |
| `likelihood_integrable`, `particleLaw_ratio_density` [R], `integral_log_ratio_eq`, `entropy_likelihood_identity_assembly` (FB1-4) | 30, 110, 50, 40 | `productLaw f t N = volume.withDensity (∏ f t)`: small lemma not in Part A (`productLaw_eq_pi` only); write it (`Measure.pi_withDensity`-type, ~40 lines) |
| `particleLaw_exchangeable`, `laws_probability`, `entropy_to_marginals_assembly` (FC1-3) | 30, 15, 70 | Part A `klDiv_marginal_mul_le`, Pinsker |
| `expected_likelihood_bound`, `small_N_constants`, `marginal_arith`, `kl_per_particle_arith`, `repulsive_main_from_plan_assembly` (FD1-5) | 50, 30, 40, 30, 100 | |
| `repulsive_main_extended_from_plan`, `repulsive_main_from_extended` (FE1-2) | 5, 8 | proved |
| `linear_core_residence_proof`, `example_isShortDatum`, `example_solution_exists`, `example_data_class` [R], `example_nonstationary`, `repulsive_example_assembly` (FE3-8) | 30, 100, 10, 600-800, 60, 20 | |
Constants chain of `likelihood_stop_removed`: `χ` (`radialCutoff_exists`) → `Cext` (`exterior_integral`, independent of `B`) → `B0` (`likelihood_identity`) → `L0` (FA3) → `A` → `B := A+1` → `(C_B, c_B, γ, N₀)` of `exterior_integral` at `B`; tuning (before `B`) and `(C_i, c_i, γ_i)` of `inner_primitive_comparison` at `(B, 5)`; `(C_l, c_l, γ_l)` of `large_work_test` at `(B, Csize := C_i, 5, tuning)`; `N₀` = maximum with the `N₀` of `stop_grid` (`T+1 ≤ N`), `stopped_integral_inequality`, `outer_exp_absorbs`; `C := max(A, C_B + C_i + C_l)`, `c := min(c_B, c_i, c_l)`.

## 3. How the headline theorems follow, and the file layout
`repulsive_main_from_plan` (4th theorem of `Final/Main.lean`) is statement-identical to `repulsive_main_extended`; `repulsive_main` follows from it (σ ≤ δ/1000 ⇒ σ < δ/2).  `Setting/Law.lean` is UPSTREAM of `Final/Main.lean` (`MainConclusion`, `DensityVersion` are used in `Final/Main`), so the two headline theorems cannot stay in `Law.lean`.  Recommended layout: new `Final/Headline.lean` (`import RepulsiveChaos.Final.Main`) with `repulsive_main_extended`, `repulsive_main` (bodies of FE1, FE2); delete these two `sorry` from `Setting/Law.lean`; `repulsive_example` and `linear_core_residence` in a new `Setting/Example.lean` (imports Part A `CoulombCutoff.Infra.VP.NonVacuity`, which `Setting/Basic.lean` does not import).  No downstream user of the two headline names exists inside `RepulsiveChaos` (grep: only `Final/Main.lean` mentions them in a docstring).  `repulsive_main_from_plan` can be renamed `repulsive_main_extended` once `Law.lean` no longer states it.

## 4. Names to `#check` before writing
`likelihood_identity`, `likelihoodRate_norm_le`, `stop_likelihood_regular`, `stopTime_facts`, `stop_grid`, `transferred_tests`, `likelihood_transfer`, `outer_sampleGood_inter`, `exterior_integral`, `likelihoodEnvelope`, `inner_primitive_comparison`, `large_work_test`, `referenceFlow_exists`, `particleLaw_density`, `particleFlow_facts`, `goodInitial_characterize`, `markLaw_facts`, `productLaw_eq_pi` (Part A), `CoulombCutoff.klDiv_withDensity_eq_integral_log`, `CoulombCutoff.klDiv_marginal_mul_le`, `CoulombCutoff.pi_map_perm`, Part A Pinsker (`Infra/Probability/Pinsker.lean`), `CoulombCutoff.exists_vpSolution_of_isShortDatum`, `CoulombCutoff.IsShortDatum`, `outer_exp_absorbs`, `preStop_path_caps`.

## 5. Dependency graph of the open theorems of Part D (56, checked once)
Import order of the files containing open theorems (verified from the `import` lines): `Stress.{Correction,Work}` → `Fast.{Metric,Passages}` → `Long.{Groups,Affine,Observations,Endgame}` → `Step.{Prices,Comparison}` → `Restart.{Shells,Variations,Assembly}` → `Blocks.{Selection,Rescale,Impulse,Endgame}` → `Final.Main`; `Setting.Law` is imported by `Infra.Flow` (above everything), so the file DAG has no cycle.  Edges of the PROOF ROUTES (from the blueprint files `STRESS-REST`, `FAST-PROOFS`, `LONG-PROOFS`, `STEP-REST`, `RESTART-PROOFS`, `BLOCKS-PROOFS`, this one); `⇒` = used by; proved library results in brackets:
```
STRESS (5)
  pair_correction_bound, transition_correction_bound  ⇒ stress_action_bound
  stress_action_bound  ⇒ [stress_three_budgets, stress_continuation (proved from it)]
  [stress_three_budgets, stress_continuation] ⇒ growing_work_bound (D14), removable_work_bound (D15)
  (D15 is the case Tnom = p.T of nominal_removable_bound, see BLOCKS-PROOFS)
FAST (6)
  trim_frame_budget, fast_ranks, fast_exterior_discard, active_duration_finite ⇐ [stress_three_budgets]
  fast_ranks, active_duration_finite, [stress_three_budgets] ⇒ fast_impact_budget
  trim_frame_budget, fast_impact_budget, [convex_gap_metric, marked_metric_bound] ⇒ fast_passage_bound
LONG (12)
  group_midpoint_facts, group_tent_facts, group_observer_bound (Groups)  ⇐ [chain/family lemmas]
  long_discard_budget ⇐ fast_passage_bound (Observations imports Fast.Passages)
  group_cost_sum, group_gap_bound, group_width_price, long_angle_bound, long_passage_bound (Affine)
      ⇐ group_* facts, long_discard_budget, trim_frame_budget, stress_action_bound (finiteness of stressJ)
  negative_from_occupation, prefix_input_from_occupation ⇐ fast_passage_bound, long_passage_bound, group_cost_sum, stress_action_bound
  block_work_rescaled (D16) ⇐ D14, D15
STEP (4)
  relative_pair_comparison ⇒ comparison_from_prices;  geometric_step_tests, comparison_from_prices ⇒ short_step_comparison
  short_step_comparison ⇐ [exterior_step_test, cube_shape_test, projected_virial, component_geometry]
RESTART (9)
  restart_shell_decompose, shell_taylor, shell_gradient_gram, repeated_source_mass, clipped_coefficient_test ⇒ shell_variation_test
  shell_taylor ⇐ MISSING INFRASTRUCTURE field_contDiff_two, reference_flow_C11  (not yet theorems; to write first)
  short_step_comparison, shell_variation_test ⇒ restart_step_test;  canonical_primitive_test (⇐ [primitive_product_test, omit_rows])
  canonical_primitive_test, restart_step_test ⇒ inner_primitive_comparison   (large work left signed)
BLOCKS (12)
  launch_group_test, construct_entries ⇒ regular_block_geometry ⇒ regular_crossing
  D14, D15, D16 ⇒ block_rescaling ⇒ block_absolute_and_score;  nominal_removable_bound (⇐ same re-run as D15)
  regular_crossing, block_absolute_and_score ⇒ mixed_impulse_bound
  regular_crossing, [projected_virial] ⇒ velocity_entry_charge
  velocity_entry_charge, nominal_removable_bound, block_rescaling, prefix_input_from_occupation ⇒ block_entry_count
  all of the above + launch_group_test, construct_entries, [transferred_tests] ⇒ growing_block_test  (truncation induction, chief's decision)
  growing_block_test, short intervals ⇒ large_work_test
FINAL (4) and SETTING (4)
  [exterior_integral (proved)], inner_primitive_comparison, large_work_test ⇒ likelihood_stop_removed
  [F3, F4, Part A] ⇒ entropy_likelihood_identity ⇒ entropy_to_marginals
  likelihood_stop_removed, entropy_likelihood_identity, entropy_to_marginals ⇒ repulsive_main_from_plan = repulsive_main_extended ⇒ repulsive_main
  [Part A VP existence] + FE6 ⇒ repulsive_example;  linear_core_residence (elementary)
```
**Circularity check: none found.**  Every route edge goes from a later layer to an earlier one in the order Stress < Fast < Long < Step < Restart < Blocks < Final.  The delicate points, all checked:
(i) `stress_action_bound` is needed for the finiteness of `stressJ` in `Fast` and `Long`, and is itself proved from `pair_correction_bound`, `transition_correction_bound` and the chord lemmas, none of which uses `D14/D15` or Fast (STRESS-REST order of writers: A, B, C before D; FAST-PROOFS item on `stress_action_bound`);
(ii) `D16` is in `Long/Endgame` but its proof only calls `D14/D15` (upstream); `prefix_input_from_occupation` uses `fast_passage_bound`/`long_passage_bound` (upstream) and no block statement;
(iii) `short_step_comparison` (Step) is used by `restart_step_test` (Restart), not the converse;
(iv) `Blocks` uses `Restart` only through the definitions (`shortIntervals`, `largeStepWork`); `large_work_test` is downstream of `growing_block_test` and `inner_primitive_comparison` of Restart does NOT use it (it leaves `largeWork` signed): the use `inner_primitive_comparison` + `large_work_test` happens in `Final`;
(v) the tie circularity inside `growing_block_test` is resolved by the truncation induction (BLOCKS-PROOFS).
The only OPEN INFRASTRUCTURE needed by several routes and not yet a statement: `field_contDiff_two`, `reference_flow_C11` (shell_taylor, shell_gradient_gram, restart lemmas that use `D²E`, `Dφ`), plus the small lemma `productLaw f t N = volume.withDensity (∏ f t)` (FB2).

## Correction 2026-12-24 (found by dot W1, checked by the chief)

`stopped_integral_inequality` (FA6): hypothesis `0 ≤ Cext` added (with `τ = 0`, `Cext = -4/T` the conclusion at `t = 0` reads `0 ≤ -p`). `exterior_integral` supplies a positive constant; no frozen statement changes.
