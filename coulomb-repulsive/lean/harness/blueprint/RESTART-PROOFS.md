# RESTART-PROOFS — the 10 open theorems of Restart/{Shells,Variations,Assembly}.lean (blueprint)

File: `harness/blueprint/lean/RestartProofs.lean` (1378 lines, 86 statements, compiles with only `sorry` warnings; imports `RepulsiveChaos.Restart.Assembly`, so every definition is the library one; local additions: `ShellSetting`, `DyadicData`, `nearPiece`, `shellB`, `localSet`).
Paper: tex 781-1067 (proof of Prop. `I:main`); older routes/sizes in `RESTART.md`.  Every lemma is meant to have `< 150` proof lines; [R] marks the ones near the limit.  Docstrings in the Lean file carry the proof route of each lemma.

## 0. Truth check (done first)
**One STATEMENT_ISSUE (quantifier order, statement is true but cannot be used): `shell_variation_test`.**  `Cdel Kdel` are INPUTS, the retained-list constants `C K` are OUTPUTS chosen afterwards.  `restart_step_test` must intersect the retained lists `S₀^(k)` of
`≤ 4m+2 ≈ C logScale N` shell tests and then restrict further (whole components), and the statement only lets one use `S ⊆ S₀^(k)` with `|S₀^(k) \ S| ≤ Cdel L^Kdel p`.  Since `|S₀^(k) \ ∩S₀| ≲ (#shells)·C(Cdel)·L^K(Kdel) p`, one needs `Cdel ≥ #shells · C(Cdel)` and
`Kdel ≥ K(Kdel)+1`: a fixed-point problem the statement does not solve.  The proof gives `B C K` independent of `Cdel Kdel` (only `γ N₀` depend on them, through the union over `exp(pL^Kdel)` lists).  **Fix** (`shell_variation_test_corrected` in the Lean file):
`∃ B C, … ∃ K, ∀ Cdel Kdel, 0 < Cdel → ∃ γ … ∃ N₀ …`; the library statement follows from it, so only the statement order changes (this is how the chief should edit it; `Cdel := Cstep·Ccomp + m·C + 1`, `Kdel := max K Kstep + 2`, lemma `retained_list_bookkeeping`).
The same pattern does NOT occur in `canonical_primitive_test` (its `Cdel,Kdel` clause concerns arbitrary lists, not sublists of `canon`).

The other 9 statements are TRUE as stated.  Points where a careless proof fails:
1. `restart_shell_decompose`: no `Csh` argument (md is older).  `ε = 2R/2^M`, `M = ⌊log₂(2RN⁵)⌋` so the top piece has `r = R` exactly; `core ∈ [2^m ε, 2^{m+1} ε)`; pieces `m, m+1` merged into ONE interface shell `r = core`; all other pieces avoid the sphere; `K₀ = piece 0` supported in `|x| < 2ε < 4N^{-5}`; `M ≤ 9 logScale N`.  The global Lipschitz clause across the sphere needs `lipschitz_off_sphere` (piecewise C¹ + continuity).
2. `primitive_tiny_ball`: deterministic.  MUST use `shell_Q_sup` (no `+1`), not `primitive_shell_bounds` (its constant has `+1`, giving `q/r ~ N⁴` per pair).  Pair bound `q core^{-2} N^{-5}`, `N²` pairs, `γ = 1`.
3. `shell_taylor`: true, but **three missing infrastructure items**: (a) `E f t ∈ C²` with bounded `D²E` (`field_contDiff_two`; the library `field_score_derivatives` bounds of `iteratedFDeriv` for `j = 2,3` are junk-value statements without differentiability; route via `kernelConv_C2_holder` of CoulombCutoff, needs `ρ_t ∈ C^{1,α}`);
   (b) the reference flow `φ u t` is `C^{1,1}` in the initial phase with the position factor `‖(Dφ e).1‖ ≤ Λ(‖e.1‖ + |u-t|‖e.2‖)` (`reference_flow_C11`; `ReferenceFlow` has NO differentiability in `z`); (c) the `HasFDerivAt` clause needs the per-slice a.e. statement (`shell_gradient_ae_slice`: for EVERY `z`, a.e. `z'`), stronger than the `μ⊗μ`-a.e. clause, because it is used for `∫ g z z' = 0` in `shell_gradient_gram`.
   The `ell` term inside `shellVisit` is essential (gives `I ≥ time_in_ball/lagEnd`).  The shell kernel is only Lipschitz at the core sphere hence the annulus term; the row (mean) terms are smooth after moving derivatives to the density: bounds `∝ ‖K‖_{L¹} ~ Csh r³/max²`, with no negative powers of `r` (`shell_row_terms_C2`).
4. `shell_gradient_gram`: needs measurability of `g` (`measurable_fderiv_with_param`-type, `P` jointly continuous) and the slice lemma above; `I` is symmetric (depends on norms only), `P` symmetric.
5. `repeated_source_mass`: `‖clip A‖ ≤ ‖A‖`; main term via `two_time_mass` dyadic sum `Σ y^{-2} min(y³,r³,y³r³/g³) ≲ r³/(r+g)²` (no log), then `∫_0^D∫ du dv/(r+u+v)² ≤ log(1+D/(ρ+s0))`: `O(L)` on `[0,R]`, `O(D/R)` on `[R,τ]` ⇒ `Dσ² + R + τD/R`.  `hB` unused (harmless).
6. `clipped_coefficient_test`: true (paper `I:coeff`); `Cstep` unused; `J` is an arbitrary fixed class; `ell ∈ [N^{-6},1]` holds for every valid shell (`shell_ell_range`).
7. `shell_variation_test`: third conjunct is a deterministic corollary of the second (row sums `≤ C L^K(1+m)`); `γ < δ` must be small (Bernstein range term vs the union over `exp(pL^C)` lists); apply `omit_rows` to `U = I/(B(1+m))`, `θ = 1/6-δ/8 = likelihoodScale`'s exponent; colour classes by P5 (`conditional_signed_test`, `conditional_nonnegative_test`) + `bad_colour_fraction`.  Sources `k = j` are removed with `C₁ → 2C₁` and treated by `disjoint_tuple_test` (`repeated_source_sum`).
8. `canonical_primitive_test`: true; the `P`-sum on `canon` comes from `primitive_product_test` (`S = univ`, bound `p τ N^{-γ}`) plus rows from ALL centres (omit_rows, so `removed` rows are controlled) and a crude sup bound `|P|+τ|B| ≤ C L q/core` (pairs inside the removed set: `p² L q/core ≪ p N^{-γ}`); last clause concerns `primitiveB` (not `P`) and uses `τ|B|` rows, whence the division by `avgTau` in `canonical_arith` (still true: exponent `1/6-17δ/12` vs `1/6-δ/8-γ`).
   Row exponents: `U = q r/max(r,core)² ≤ q/core = D N^{-δ}`, so `ΣU(1+m) ≲ q/core + τR`, `τR ≤ D N^{-δ/12}`: any `γ < δ/12`.
9. `restart_step_test` = `short_step_comparison` conclusion ∧ endpoint error; legitimately uses `short_step_comparison` (Step is upstream of Restart, open, task STEP-REST) with the SAME tuning.  Forward tests are on `Y = refStep s false b` (law `productLaw f b N` by transfer from `a`), backward on `physical s b`.
   The large-increment case split of the paper collapses: `M(w) ≥ U w min(w,1) I` and `M` is monotone, so a deterministic pair lemma (`pair_remainder_deterministic`) bounds ALL increments by `M(C₁‖c_i‖/ell)` + `(U/ell) I R_i` with `R_i = stepRemainder` (`coefficient_vs_error`): flagged coefficient ⇒ `‖c_i‖ ≥ ell`.
10. `inner_primitive_comparison`: plausible, with a **paper-level gap to confirm**: the "remaining pairs" estimate (`step_remaining_pairs`, paper l.820-826: omitted centring `pDR`, small components meeting an omitted label `p(s²+sD)`, Bernstein test between components) is only sketched in the paper; the between-components test is not in the library.  Per step `stepAbsoluteError ≤ C L^K R` is `≫ D` but summed over `T/D` steps is `N^{1/6-δ/4} ≪ p`: fine, `γ < δ/8`.

Quantifier-order check (all `_assembly` statements copy the library statement verbatim): `∃ C c γ …` after `B meshPower`, `∃ K N₀` before `f φ N`; `ShellSetting` packs `2 ≤ N`, data, flow, `t ∈ Icc 0 T`, validity; every shell lemma has the shape `∃ B …, ∃ N₀, ∀ N f φ t late sh, N₀ ≤ N → ShellSetting …`.  `k ≥ 2`/`n = 0`: `2 ≤ N` always carried; `m = 0` shells and `w = 0` annulus are covered (`Icc 0 1`, sphere null).  Measurability: `shellGradient_measurable`, `pairs_avoid_null` (measurable null superset so `SampleGood` survives), events of `transfer_step_events` are preimages of the measurable `G`s of the shell tests under continuous maps.

## 1. Order for the writers
A. Pure/arith (no library state): `restart_dyadic_params`, `radial_profile_bounds`, `coreForce_scaling`, `coreForce_unit_{inner,outer}_bounds`, `lipschitz_off_sphere`, `tiny_ball_arith`, `shell_scale_facts`, `shell_ell_range`, `clip_norm_le`, `double_time_integral`, `colour_average_identity`, `half_sum_dominates`, `signed_colour_average`, `positive_colour_average`, `deletion_robustness`, `pairSum_remove_bound`, `canonical_arith`, `retained_list_bookkeeping`, `shortIntervals_facts`, `sampleGood_inter`, `colour_lists_union`.
B. Part RD (decomposition): `nearForce_pieces`, `lower_piece_valid`, `upper_piece_valid`, `interface_shell_valid`, `residual_piece_props`, `restart_shell_decompose_assembly`.
C. Part TB: `tiny_ball_pair_sup`, `avgTau_window`, `primitive_tiny_ball_assembly`; `tiny_ball_B_sup`.
D. INFRASTRUCTURE (prerequisite of ST): `field_contDiff_two` [R ~250, split], `reference_flow_C11` [R ~200, split first/second order].
E. Part ST: `shell_visit_and_primitive_bound`, `shell_visit_mean`, `shell_annulus_mean`, `shell_cost_bounds`, `shell_kernel_taylor`, `shell_row_terms_C2` [R], `shell_primitive_lipschitz` [R], `shell_gradient_bound`, `shell_gradient_ae_slice` [R], `shell_taylor_remainder_ae` [R split pair/row/bookkeeping], `shell_taylor_assembly`.
F. Part GG: `shellVisit_symm`, `shellGradient_measurable`, `shellPrimitive_centred`, `shellGradient_mean_zero`, `shell_gradient_gram_bounds`, `shell_gradient_gram_assembly`.
G. Part RS: `impulse_norm_le`, `past_future_pair_mass` [R: dyadic sum / measure], `repeated_source_main_term`, `repeated_source_mass_assembly`.
H. Part VT: `visit_row_list`, `gram_row_list`, `signed_colour_tail` [R], `positive_colour_tail`, `repeated_source_sum`, `shell_variation_test_assembly` (+ `shell_variation_test_corrected`); Part CC (`clipped_coefficient_test`): `clip_bounds`, `exterior_below_clip`, `exterior_impulse_sums` [R ~250], `local_degree` [R], `encounter_prices` [R ~300, hardest piece], `clipped_coefficient_test_assembly`.
I. Part CP: `primitive_split`, `shell_B_bound`, `near_primitive_crude`, `canonical_rows`, `canonical_primitive_test_assembly`.
J. Part RT: `geometric_output_restrict`, `impulse_eq_fullImpulse`, `coefficient_vs_error`, `pairs_avoid_null`, `pair_remainder_deterministic`, `transfer_step_events`, `restart_step_test_assembly`.
K. Part IP: `pair_primitive_ftc`, `step_inner_identity`, `step_remaining_pairs` [R, gap], `B_integral_small` [R], `list_change_bound`, `inner_primitive_comparison_assembly`.

## 2. Assemblies (statement = library statement)
`restart_shell_decompose_assembly` (RD), `primitive_tiny_ball_assembly` (TB), `shell_taylor_assembly` (ST), `shell_gradient_gram_assembly` (GG), `repeated_source_mass_assembly` (RS), `shell_variation_test_assembly` (VT; follows from `_corrected`), `canonical_primitive_test_assembly` (CP), `restart_step_test_assembly` (RT), `inner_primitive_comparison_assembly` (IP). ; `clipped_coefficient_test_assembly` (CC).

## 3. Names to `#check` before use
`shell_Q_sup`, `shell_centred_pt`, `shell_row_bound'`, `shell_pair_time_bound`, `characteristic_visit`, `primitive_transport`, `primitive_product_test`, `pcPiece pcW pc_decomp pcW_telescope`, `omit_rows`, `disjoint_tuple_test`, `two_time_mass`, `repulsive_position_mass`, `conditional_signed_test`, `conditional_nonnegative_test`, `bad_colour_fraction`, `transferred_tests`, `likelihood_transfer`, `stop_grid_absorb`, `outer_global_joint_C1`, `outer_global_velocity_derivatives`, `coreForce_bound_proof`, `kernelConv_C2_holder` (CoulombCutoff, `FieldTools.lean`), `step_extrema_facts`, `refStep_continuousOn`, `physical_continuous`, `centredScore` linearity in the kernel (`centredScore_add`-type lemma may not exist).

## 4. Dependency notes
- `Restart` uses `short_step_comparison` (open, STEP-REST) in `restart_step_test`, `transferred_tests` (proved), `primitive_product_test` (proved) and `Blocks` handles the signed `largeWork`; no cycle found so far (full graph in FINAL-PROOFS).
- All of `restart_step_test`, `inner_primitive_comparison`, `short_step_comparison`, `geometric_step_tests` must be instantiated with ONE tuning (the one of `short_step_comparison`).
- The shell lemmas ST/GG/RS/VT are used only through `shell_variation_test`; CP only through `canonical_primitive_test` (used by `inner_primitive_comparison` and the Final theorems).

## Decisions of the chief (2026-12-24)

1. `shell_variation_test`: the correction is approved and made in `Restart/Variations.lean` (`∃ B C K, ∀ Cdel Kdel, ∃ γ N₀`). The Lean blueprint has only the corrected form (`shell_variation_test_assembly`); `_corrected` is removed.
2. `step_remaining_pairs`: there is no gap in the paper, only brevity. (c) At a fixed time, for every label `i`, `N⁻¹ ∑_{j : d ≤ |x_i-x_j| ≤ 2R} |x_i-x_j|⁻² ≤ C L (R + p D)`: dyadic shells `r_k = 2^k d ≤ 2R`,
   each with at most `C (N r_k³ + p)` labels, so the sum is `≤ C ∑_k (r_k + p/(N r_k²)) ≤ C (R + p/(N d²))` and `N⁻¹ d⁻² ≤ C D`. This is conjunct 3 of `exterior_step_test` with the sum cut at `2R`: the counts are proved in
   `Step/Exterior/Count.lean`; add there a lemma `exterior_row_short` (sum up to `2R`), no new Bernstein test is needed. The transfer to the actual array and the exceptional times are as for the other tests (`transferred_tests`).
   With `O_L(p)` omitted labels and time `D` the cost is `O_L(p D (R + p D)) ≪ p D`. The centring terms cost `p · D · N · N⁻¹ · O(R)`.
3. The infrastructure items (D: `field_contDiff_two`, `reference_flow_C11`) come first; `ρ_t ∈ C^{1,α}` is part of the data class (check in `Setting/*`), otherwise report.

## Correction 2026-12-24 (haikuC35, chief): VT7, VT8

- VT8b `positive_colour_average`: the inner sum in the conclusion is over `k ≠ i, k ≠ j` (the hypotheses do not see `C i i`). The coefficient of `i` in the library has no source `k = i`.
- VT7 `colour_lists_union`: hypothesis `1 ≤ N` added (for `N = 0` the claim is empty of sense, `0^{-100} = 0`).
- VT8a' `signed_colour_average_sources` (new): the signed test of VT5 has coefficients which depend on the marks of the class `I` only, that is `c_i = Σ_{k ∈ I, k ≠ i} A_{ik}`. They change with the colouring, so VT8a (with `X i j` fixed) does not apply; the trilinear version with factor `8` does. In the assembly VT11, step (iv), read VT8a' for VT8a.
* **ST11** (chief): split into TS1–TS8 at a fixed lag, both marks moved at once, in `lean/ShellTaylorSplit.lean`. The window of the annulus only sees `exp((1+C) lagEnd) → 1`, not the constant of `reference_flow_C11`; the statement is correct for every `ball ≥ 8`.
