# F-LEVEL1: Level 1 statements of Part F (file `blueprint/lean/Level1.lean`)

Compiled from `coulomb-repulsive/lean` with `lake env lean ../../coulomb-below-two-thirds/lean/harness/blueprint/lean/Level1.lean`: 0 errors, 40 theorems, 25 `sorry`, 15 proved. Namespace `PartF.Level1`; imports D (`Blocks.Impulse`, `Blocks.MixedBounds`, `Infra.Product`, `Step.Exterior.Cover`, `Step.Exterior.Bernstein`, `Infra.Convex.DeterminantIntegrability`). Level 0 is not imported (separate file): T2 etc. are cited.

## 0. Honest status: interface statements
The setting of PLAN F-S1/F-S2 (force `K_eps` with the smooth transition, the characteristic flow, encounter weights `H_ik`, `B_ik`, `W^z_ij`, the hatted impulses `J^`) does not exist in Lean. Items 1.6-1.12, 1.14-1.16 are therefore stated as **interface statements**: the paper objects enter as abstract functions (marks, measurable pair functions, kernels with derivative bounds), the hypotheses are exactly the inputs the proof of record uses, the docstring has `ABSTRACTED:` and the instance. Where an item is a pure tuple count, the shared engine is `grid_tuple_count` (proved from D `disjoint_tuple_test`) and `tree_row_probability` (1.8). "Level 2" below = the setting definitions that make the instance statements.

## 1. Table

| Item | Theorem(s) | TeX lines | Size (lines) | Inputs | Status | [R] |
|---|---|---|---|---|---|---|
| 1.1 F88 | `shell_translation_majorant`, `product_estimate`, `moment_kernel_exists` | see ISOLATED-PROOFS item 1 | 150+120+150 | L0 T3 `near_identity_pushforward`, L0 `moment_matrix_det_pos`, Fubini | sorry | `product_estimate`, `moment_kernel_exists` |
| 1.2 F107 | `kernel_shift_derivatives`, `first_order_cancellation` | see item 2 | 120+80 | Mathlib `iteratedFDerivWithin` chain rule; L0 `induced_matching_colouring` (S2) | sorry | S1 and S3 abstracted |
| 1.3 F71 | `grid_interpolation` (proved), `mean_bias_bound`, `clipping_bias`, `near_cover_probability`, `far_cover_probability` | see item 3 | 0+60+40+120+60 | D `bad_cover`, `fibre_signed_vector` | sorry (1 proved) | near/far |
| 1.4 F44 | `random_subset_hits`, `case_inequality_small` (proved), `two_visit_mean_bound` | L2874-3082 | 120+0+60 | L0 `sampling_miss_prob`, `row_sum_tail`, `median_separation`, `case_inequality_gg` | sorry | `random_subset_hits` |
| 1.5 F23 | `convexity_defect_hessian`, `shell_sum_geometric` | L846-1100 | 80+40 | D `Infra/Convex/*` (L4 = `determinant_integrability`, cited) | sorry | `convexity_defect_hessian` |
| 1.6 F102/F101 | `grid_tuple_count` (proved), `tree_mean_bound`, `boundary_volume_bound`, `column_calculation` (proved) | L7425-8080 | 0+70+80+0 | D `disjoint_tuple_test`; L0 `boundary_probability_le` | sorry (2 proved) | `tree_mean_bound`, `boundary_volume_bound` |
| 1.7 F106(b) | `heavy_entry_bound` (proved), `schur_test`, `price_engine_bound` (proved) | L8497-8890 | 0+30+0 | 1.6 | sorry (2 proved) | |
| 1.8 F109 | `tree_row_probability` | L9188-9460 | 80 | 1.6 `tree_mean_bound`, D `disjoint_tuple_test`; L0 `colour_decoupling` | sorry | yes |
| 1.9 F110 | `shell_derivative_majorant`, `majorant_split` (proved) | L9420-9590 | 180+0 | 1.1 | sorry (1 proved) | `shell_derivative_majorant` |
| 1.10 F97 | `marker_properties`, `prod_one_sub_diff_le` (proved) | L6869-7190 | 70+0 | Mathlib `ciSup` | sorry (1 proved) | `marker_properties` |
| 1.11 F104 | `marker_excess_cost` (proved) | L8079-8347 | 0 | 1.10; L0 `ref_position_difference` | proved | |
| 1.12 F112 | `scalar_bernstein_independent` | L9657-9880 | 60 | D `fibre_signed_vector` (d=1), 1.2, 1.6, 1.10 | sorry | yes |
| 1.13 F118 | `catalogue_family_tail`, `factorial_tail_arith` (proved), `family_union_exponent` (proved); W1 = `random_subset_hits` | L10446-10519 | 20+0+0 | L0 T2 `disjoint_witness_tail`, 1.4 | sorry (2 proved) | family prescribed before marks |
| 1.14 F119 | `rlog_opnorm_le`, `speed_ratio_lower`, `bounded_overlap_sum`, `occupation_from_test` (all proved) | L10520-10602 | 0 | D `fderiv_rlog_opNorm_le`, `rlogCoef_mul_add_le`; L0 `velocityJ_norm_le` | proved | |
| 1.15 F116 | `line_occupation_integral`, `occupation_sum` (proved), `tent_scaling` (proved) | L10082-10256 | 50+0+0 | 1.13, 1.14 | sorry (2 proved) | |
| 1.16 M10 | `moderate_levels_union` (proved) | L11015-11130 | 0 | L0 `moderate_charge_sum`, 1.13 | proved | |

Total sizes of the `sorry` proofs: about 1500 lines.

## 2. Doubts about the paper and statements (also sent to main)
**Verdict of the chief (2026-12-24): none of these is an error of the paper.** (2) L4745-4760 treats the centring ("individual bound after centring", "subtracted means are negligible");
the added hypothesis is the explicit form. (4) L9211 assumes distinct vertices and the displayed products are trees. (6) avoiding `4R` is more than enough: `3.9R` suffices, our statement is the
sharper one. (7) constants only. Status (2026-12-24): refutation pass done by a second auditor (F-LEVEL01-AUDIT.md): 12 statements of Level 0 true; in Level 1 four false statements found and repaired
(`marker_properties` (iii), `mean_bias_bound`, `moment_kernel_exists`, `kernel_shift_derivatives`; Lean refutations of two of them in blueprint/lean/refuted/). Levels 0 and 1 are FROZEN
for the writers, packages P1-P10 of the audit file.

1. All interface statements: faithful instance needs F-S1/F-S2 (Level 2).
2. 1.3 `far_cover_probability`: the paper's `|X_k| <= 4 t_*` does not control the centring terms; hypotheses `mInf`, `n*mInf <= b0` added.
3. 1.7: do not import `h^2 B_* << 1` into F106(b); the exclusion `h^2 B <= gamma_0` replaces it (`heavy_entry_bound`).
4. 1.8: holds for distinct vertices only (paper L9211); coincidences (triangle `H_ik H_jk H_ij`) are not covered and are false in general.
5. 1.4 `random_subset_hits`: needs `lam_s > 0` and `c_2 > 0`; with `M-x > pi` there is no per-slab bound (paper restriction).
6. 1.10 `marker_properties`: the jitter radius `1/10` with `omega = 0` from `3.8` gives avoid-threshold `3.9 R`, not the paper's `4R`.
7. 1.14 `rlog_opnorm_le`: constant 4 instead of the paper's 2 (D's lemma); harmless. Also `k >= N^{2nu} sqrt p` is needed (S5 prefactor), true for `k = p`.
8. 1.15 Claim B insertion and Claim C are not stated (G5, G4, setting).
9. 1.5 `convexity_defect_hessian` assumes `C^2` for `phi` (paper mollifies, D `Mollifier.lean`).

## 3. Writer packages (300-400 lines each, independent)
- **W-A (1.1)**: `shell_translation_majorant`, `product_estimate` (needs L0 T3 stated, not proved), `moment_kernel_exists`. About 400 lines.
- **W-B (1.2 + 1.3 rest)**: `kernel_shift_derivatives`, `first_order_cancellation`, `mean_bias_bound`, `clipping_bias`. About 300 lines.
- **W-C (1.3 covers + 1.4)**: `near_cover_probability`, `far_cover_probability` (from D `bad_cover`, `fibre_signed_vector`), `two_visit_mean_bound`. About 240 lines; add `random_subset_hits` (120) for 360.
- **W-D (1.5 + 1.6)**: `convexity_defect_hessian`, `shell_sum_geometric`, `tree_mean_bound`, `boundary_volume_bound`. About 270 lines; add `schur_test` (30) and `line_occupation_integral` (50) for 350.
- **W-E (1.8 + 1.12 + 1.13)**: `tree_row_probability`, `scalar_bernstein_independent`, `catalogue_family_tail`. About 160 lines; add `marker_properties` (70) and `shell_derivative_majorant` (180, may be separate) for 410.
- **W-F (Level 0 dependencies, not Part F Level 1)**: T2, T3, `row_sum_tail`, `colour_decoupling` are Level 0 sorries and independent of the above.
Level 1 depends on Level 0 only through citation; no import is needed.

## 4. Generalisations of Part D (PLAN G1, G4, G5, G6)
Section 17 of ISOLATED-PROOFS says none is needed for 1.1-1.16 except Claim B of 1.15. Level 1 needs none (nothing imports G-parts). For the later levels:
- **G1** (profile `g`): `coulomb-repulsive/lean/RepulsiveChaos/Stress/Setting.lean` (`StressParams`, `dimForce`), `ForceBounds.lean`; about 150-250 lines of changes (parameter threading, the bounds are scale-free).
- **G4** (`block_work_rescaled`, `lam = s^2/W^2`): `Stress/NearBudget.lean`, `Blocks/Launch/*` work lemma; about 100-200 lines.
- **G5** (`TentOccupation` hypothesis in `negative_from_occupation`): `Long/Observations.lean`, `Long/Endgame.lean`; about 150 lines. Needed for Claim B of 1.15 (`tent_scaling` is the inequality inserted).
- **G6** (tent lemma `sel:local` / `long_chord_lower`): `Long/Endgame.lean` tent lemma; about 100-150 lines.
Estimates are from the file names in PLAN.md and were not re-measured by editing.

## 5. Level 2 list (to make the interface statements faithful)
F-S1 force `K_eps` with `zeta` transition and its derivative bounds (instance of 1.1, 1.2, 1.9); F-S2 characteristic flow and encounter weights `H_ik`, `B_ik`, `W^z_ij`, hatted impulses (instances of 1.6-1.12); the standing good event `G1-G5` of F116 (instances of 1.15 Claim A, C); the launch-group tuple of F118 (instance of 1.13 W3); the test `g` with its jumps (1.14 S5); the entry-count template L10603-11010 (1.16).
