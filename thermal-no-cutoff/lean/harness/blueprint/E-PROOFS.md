# Part E: proof plan for the 37 open infrastructure statements of Gate E2a

Format as Part D `STEP-REST.md` / `BLOCKS-PROOFS.md`.  Companion statement files (sorry only, all compile against the
E2a oleans): `lean/GreenProofs.lean`, `lean/FlowProofs.lean`, `lean/OneSidedProofs.lean`, `lean/EquilibriumProofs.lean`.
Sections: 0 conventions, 1 Green (9), 2 Flow (10), 3 OneSided (11), 4 Equilibrium (7), 5 order for writers, 6 copy-verbatim list.
`[R]` = risky (new mathematics, or at the 150-line limit).  Sizes are Lean lines.

## 0. Truth check and conventions

* No STATEMENT_ISSUE and no interface defect found in the 37 frozen statements (each was checked for the sign of the
  constants, `C < 0`, `a` outside `(0, 1/16)`, `N = 0, 1`, empty sets, zero vectors, and `x` on the singular set).
  Hypotheses that look redundant but are needed are listed per lemma ("hidden hypotheses").
* Part A is NOT copied: `coulomb_cutoff` is a path dependency of `ThermalChaos` (lakefile), and E2a `Setting/Geometry`
  and `Infra/Flow` already import it, so Part A lemmas (`CoulombCutoff.*`: flow, Liouville, density, potential, entropy,
  Pinsker) are used by `import`/`open CoulombCutoff` with the original names.  Only Parts C and D (other packages) are copied,
  with the provenance (file, theorem names) in the docstring.  In the library keep the module format of the copied files
  (`module`, `public import`, `@[expose] public section`); change only the namespace (`VPFPChaos` -> `ThermalChaos`,
  `RepulsiveChaos` -> `ThermalChaos`) and replace Part C's `import VPFPChaos.*` by the E modules that provide the same
  definitions (geometry: E2a `Setting/Geometry.lean`; Part C's `Geometry.torus/lattice/cell` coincide definitionally with E's
  `cell`, `lattice`, checked by reading both).  The blueprint statement files here are plain files (no `module`), as the
  other blueprint files.
* Mathlib names confirmed by `#check` in this task: `Laplacian.laplacian`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`,
  `HasCompactSupport.contDiff_convolution_right`, `IsAddFundamentalDomain.setIntegral_eq`, `integral_fun_norm_addHaar`,
  `Measure.measurePreserving_homeomorphUnitSphereProd`.  `Real.expNegInvGlue` is in the root namespace (`expNegInvGlue`, file
  `SmoothTransition.lean`); `reflection_sub` is `Submodule.reflection_sub`; the line-derivative integration by parts is in the root
  namespace in `Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean` (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`,
  `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`).  Mathlib also has `SchwartzMap.integral_mul_laplacian_right_eq_left`
  (Laplacian integration by parts for Schwartz functions: usable for `φ` compactly supported smooth against a Schwartz function only).
  Writers must `#check` every name before use.

## 1. Green block (`Infra/Green.lean`, file `lean/GreenProofs.lean`)

Prelude to copy first (see section 6): Part C Torus files, `latticeSub` (`Limit/Kernel.lean` 414-440), the box fundamental domain
(`Limit/Kernel.lean` `exists_unique_shift_Ico`, `box_isAddFundamentalDomain`).  Order: GA, GB, GC, GD, GE, GF.

### 1.1 `geometry_facts` -- GA1..GA5 (about 240 lines, no [R])
Sources: Part C `Setting/Sanity.lean` `wrap_mem_cell_torus`, `wrap_sub_mem_lattice_torus`, `wrap_eq_self_of_mem_cell_torus`,
`wrap_wrap_torus` (same proofs with `Int.fract`); `Infra/Torus/Periodize.lean` `unitCell_measurable`, `unitCell_volume`,
`unitCell_fundamental`.  New: `distance .torus x y` is attained at `k_i = -floor(d_i + 1/2)` (GA3), 1-Lipschitz (GA4)
-- continuity across the seam, triangle inequality and symmetry all follow from the min formula; `MeasurableEmbedding` of
`Subtype.val` from `cell` measurable (GA5).  Changes: trap case is `‖x - y‖`, everything trivial.
Edge: on a face `x_i = 1` the representative is `0`; `wrap` uses `x - ⌊x⌋`.

### 1.2 `torusGreen_exists_unique` -- GB1..GB7 (about 700 lines)
* Existence (GB5): Part C `Torus.potential` with value `0` on the lattice.  All spec clauses except `measurable`, `distribution`
  and the global `h` are Part C `potential_periodic`, `potential_contDiffOn`, `potential_integrableOn`, `potential_mean`,
  `potential_singular` (R = 1/8, `h = correction - const`).  `distribution` [R]: GB3 (Newton) + GB2 (periodic Green second identity)
  + Part C `correction_laplacian : Laplacian.laplacian correction x = 4π - periodize localSource x`; E's `laplacian` is
  coordinate-wise: GB1 `gb_laplacian_bridge` (Part C `Oddness.lean` `lap_eq_sum_basis`).
* Uniqueness (GB6): difference `D` extends to a smooth periodic `H` (singular clauses give `D = h₁ - h₂` near the lattice);
  distribution clause + GB2 with `φ = ΔH` gives `ΔH = 0`; Part C `Oddness.lean` `const_of_periodic_lap` (line 264) then `H = c`, zero mean gives `c = 0`.
* GB3 `inv_radius_distribution` [R] (new; neither Part A, C nor D has it): see docstring; split into two lemmas of at most 120 lines.
  Degenerate check: `φ ≡ 1` locally gives `0 = -4π` only if compact support is dropped; with `HasCompactSupport φ` the identity holds
  (flux of `1/r` through large spheres is cancelled by `φ`'s decay).  Hypothesis `ContDiff ℝ 2`, compact support, are both needed.
* GB2 is exactly the divergence-theorem proof of `Oddness.lean` `int_Gsq_zero` with the flux field `u∇φ - φ∇u`.
* Remaining torus-only lemma: periodic unfolding `gb_per_unfold` (copy `periodize_integral`, generalise by the periodic factor).

### 1.3 `torusGreen_facts` -- GB7 (80 lines)
Evenness by uniqueness applied to `x ↦ G(-x)`; periodic, diagonal, zero mean, smoothness, singular clause are formal; distribution clause
by applying the original to `φ ∘ neg` (the coordinate Laplacian commutes with `neg`).  Positivity-free; nothing else.

### 1.4 `torusGreen_poisson_off` -- cheap (30 lines)
Uniqueness shows `torusGreen =` Part C `potential` off the lattice, Part C `potential_laplacian` (value `4π`) and GB1.  The route via the
distribution clause in the E2a doc is not needed.

### 1.5 `green_bounds` -- GC1..GC4 (about 330 lines)
Torus pointwise bounds: Part C `Infra/ODE/RegKernel.lean` `bound_region_torus`, `exists_lattice_shift`, `unitCube`, `gradient_div_norm`,
`hasFDerivAt_norm_inv`, `fderiv_K_whole_le` (4/r³ for the Hessian of 1/r, versus true 3/r³).  The Part C
`Limit/Kernel.lean` `kernel_bounds_torus`, `K_near_bounds`, `fderiv_K_add_period_torus`, `dper` are the same statement for `K = ∇g` and
are better to copy than to redo (their `Interaction` structure carries `g`, `ε`, `c`; specialise `ε c = 1`, `g = torusGreen`).
Trap: explicit (GC2).  The integral clauses (GC3 cell translation, GC4 near/far split with Part A `integral_rpow_norm_ball`,
`integrableOn_rpow_norm_ball`; Part C `Limit/Kernel.lean` `integral_dper_rpow_near`, `integral_truncPow_torus` does the near part on the
torus exactly).  Hidden hypothesis: `0 < M`; the bound `B` depends on `M` only, not on `ρ`.

### 1.6 `mollifier_facts` -- GD1..GD3 (about 360 lines, one [R])
E2a `bump x = if ‖x‖<1 then exp(-(1-‖x‖²)⁻¹) else 0` is `expNegInvGlue (1 - ‖x‖²)` (root namespace; rewrite by `expNegInvGlue` unfolding), smoothness, support; scaling by `integral_comp_smul`; `nu a = eta a * eta a` via
`HasCompactSupport.contDiff_convolution_right`.  Radiality: `Submodule.reflection_sub` plus measure invariance.
GD1 Newton's shell theorem [R] (not in Mathlib): needed only for `0 ≤ euclidH ≤ 1/|x|` and `euclidH = 0` for `|x| ≥ 2a`.
Fallback route if the sphere-average is painful: for fixed `x`, `y ↦ 1/|x - y|` is harmonic off `x`, and a radial average of a harmonic
function equals its centre value -- but no mean-value property for harmonic functions in `ℝ³` was found in Mathlib (grep of `Mathlib/Analysis` for `IsHarmonic|mean_value|meanValue` gave nothing),
so use the explicit cylinder-coordinate computation.

### 1.7 `green_split` -- GE1..GE5 (about 450 lines, one [R])
Trap: `c = 0` and `smoothGreen + shortGreen` splits `1/r` literally.  Torus: GE4 [R]; shortGreen is the periodised `euclidH`
with at most one nonzero term since `2a < 1/8`; row integrals GE5; `smoothGreen` is `green ⋆ nu` (GE1, GE2).

### 1.8 `smooth_positive_form` -- GF1..GF3 [R] (about 600 lines)
No existing proof.  Torus (GF2): `U = G ⋆ M` is `-ΔU = 4πM`, form = `(1/4π) ∫|∇U|²`; trap (GF1): Gaussian subordination.  GF3
connects the form to the E2a `centered`.  Hidden hypotheses: ρ must be a probability density (so `M` has mass zero) -- tested
`N = 0` (empty sum, form `0`), `N = 1`.

### 1.9 `smooth_B_lower` -- GF4, GF5 (40 lines)
`Σ_{i<j} = (Σ_{ij} - Σ_{ii})/2` for symmetric arrays; `|centered| ≤ 4C/a`; `q N = 1/N` gives `-2C/a`.  Constant positive, no sign problem
(a negative `C` is excluded by `|h| ≤ C/a`).

## 2. Flow block (`Infra/Flow.lean`, file `lean/FlowProofs.lean`)

Design decision.  One mechanism gives openness, continuity, measurability and volume: the globally Lipschitz REGULARISATION
`a_ρ` of the acceleration (FD1, `θ(d/ρ)` cut of the kernel near collisions; `Φ_ρ` its flow, Part A) agrees with the true flow
as long as pairs stay `ρ`-separated (FD3), every surviving trajectory is eventually `ρ`-separated (FD4).  This is Part C's
`SepSet`/`regComp` scheme (`Infra/ODE/Measurability.lean`: `exists_margin`, `exists_extension`, `lt_lifetime_of_sep`,
`exists_sepSet_of_lt`), made autonomous and time-independent; Part C needs `pathMap_aemeasurable_of` only because of its Wiener
noise, E does not.  The lifted flow is continuous on the survival domain (FD5: open set `U` intersected with the closed half space `t ≥ 0`; every slice `t ≥ 0` is open), so measurability needs no `SepSet` Borel work.
Part D `Infra/Flow/*` (cutoff `η_n` regularisation with `safeWindow`) is a different, a.e.-based variant and is NOT needed.
Part A is imported, not copied: `exists_flow_of_lipschitz`, `IsFlow`, `flow_lipschitz_in_initial`, `continuous_flow`, `flow_unique`,
`flow_neg_comp`, `flow_bijective`, `hamFlow_measurePreserving`, `particleFlow_measurePreserving` (template for the conjugation by
`MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N)`: Part A's `particleField` has no `−∇W` and needs `IsCutoffKernel`, so
it does not apply verbatim; use `hamFlow_measurePreserving` with the E acceleration `a_ρ`), `initialLaw_eq_withDensity`,
`lintegral_fin_prod_pi`, `map_withDensity_of_measurePreserving`.
Mathlib: `IsPicardLindelof.of_contDiffAt_one` and `ODE_solution_unique_of_mem_Icc_right` (autonomous `C^1` field: local existence and uniqueness
without Part C), `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`, `Measurable.iSup`, `StronglyMeasurable.integral_prod_right'`,
`MeasurableSet.image_of_measurable_injOn`, `Measure.pi_map_pi`.

Auxiliary statements tested: `N = 0,1` (FD1 and FE5 hold; the frozen statements assume `2 ≤ N`), `b → 0` (FC4 constant `C(1+1/b)` explicit),
`t < 0` and dead states (junk of `liveFlow`: every statement carries `survives`/`0 ≤ t`), `ρ ≤ 0` (excluded by `0 < ρ`), tsum/sInf junk
(`per` only under a support hypothesis; `lifetime` is a `sSup` in `ℝ≥0∞`, no junk: empty set gives `0` and `survives` is false),
quantifier order (the velocity constant `C` of FC4 depends on `g, s` only, before `N, b, Z`; the constants of `B_correction` depend on `g, Cρ`
only, before `ρ, N, X`).

| frozen | pieces (FlowProofs.lean) | source / change | new lines | risk |
| --- | --- | --- | --- | --- |
| `local_particle_flow` | fa_singular_closed, fa_green_smooth, fa_open_smooth, fa_local_exist, fa_unique | Mathlib Picard-Lindelof; Part C `Infra/ODE/{Field,LocalExistence,Uniqueness}.lean` (`isOpen_collisionFree`, `force_contDiffOn`, `exists_local_partSol`, `isParticleSol_unique`) are the noisy analogues; add `−∇W` (`W` polynomial) and `s`; lattice closed, torus lifts in `Pos` | 270 | no |
| `lifetime_facts` | fb_liftFlow_eq, fb_lifetime_survives, fb_trajectory_restrict | by definition + fa_unique; `liveLift = liftFlow ∘ liftConfig` is `rfl` | 120 | no |
| `finite_lifetime_close` | fc_shift_invariant, fc_hamiltonian_project, fc_energy_const, fc_velocity_bound, fc_position_bound, fc_compact_set, fc_exit | Part C `Infra/ODE/Continuation.lean` (`particle_lifetime_exit`, `exists_uniform_step`, `particle_lifetime_pos`) for fc_exit (noise-free port); energy conservation is new (no energy lemma in Parts A, C, D) | 400 | fc_exit, fc_energy_const [R] |
| `flow_measurable` | fd_reg_acc, fd_reg_flow, fd_agree, fd_exhaust, fd_lift_open_continuous, fd_cell_measurable, fd_symmetric | Part C `RegKernel.lean`, `Measurability.lean`, `Field.lean` (`forceReg_lipschitz`); Part A flow API | 650 | fd_reg_acc, fd_lift_open_continuous [R] |
| `flow_volume` | fd_reverse, fd_lift_injOn, fd_injOn, fd_lift_volume, fd_descent | Part A `hamFlow_measurePreserving`; Part C `Antilip.lean` (`regSol_preimage_volume_le`) is the one-sided analogue and is not needed because Liouville gives equality; the cell descent is new | 400 | fd_injOn, fd_lift_volume [R] |
| `laws_probability` | fe_pi_withDensity, fe_diagonal_null, fe_initial_density, fe_phase_probability | Part A `initialLaw_eq_withDensity`, `lintegral_fin_prod_pi`; Mathlib `Measure.pi_map_pi` | 190 | no |
| `B_correction` | fe_B_identity, fe_potential_sup | algebra + `green_bounds` | 60 | no |
| `flow_likelihood` | fe_likelihood (uses fc_energy_const, fc_hamiltonian_project, fb_liftFlow_eq) | algebra, `thermalNorm_facts` | 70 | no |
| `sublaw_density` | fe_sublaw (uses fd_*, fe_initial_density, fe_likelihood) | Part A `map_withDensity_of_measurePreserving` (self map; here restricted bijection: adapt), Part D `Infra/Flow/Density.lean` `particleLaw_density_proof` for the pattern | 100 | no |
| `path_events_measurable` | fe_accel_wrap, fe_path_events | Part C `Measurability.lean` pattern (countable mesh); Mathlib `Measurable.iSup` | 180 | fe_path_events [R] |

Truth checks done (no STATEMENT_ISSUE): `lifetime_facts` clause 2 needs `0 ≤ t` (stated); clause 3 `T > 0`; `finite_lifetime_close` holds for both
signs because `green ≥ −C` and `green ≤ C(1+1/d)`; `flow_measurable` openness holds in the cell topology (the cell carries the subspace topology and `liftConfig`
is continuous, no seam problem); `flow_volume` `InjOn` genuinely needs both configurations in the cell (FD9); `B_correction` identity verified algebraically
(section FE5 of the Lean file); `flow_likelihood` ratio verified, constants and `Ū` cancel; `sublaw_density`: density of the push-forward is
`p(Φ⁻¹Y) = L(Φ⁻¹Y,t) p(Y)`, as stated.  `path_events_measurable`: `sSup` over the closed interval and the Bochner integral are
genuine only on the survival domain, and the frozen events contain `¬ survives T Z`, so the junk values are irrelevant.

Copy list for Flow (all with namespace change, `module` format kept): Part C `Infra/ODE/{Field,RegKernel,Measurability}.lean` only for the kernel regularisation
(`theta`, `regKernel`, `RegKernel` structure, `fderiv_K_region_bound`, `bound_region_torus`, `exists_lattice_shift`, `forceReg_lipschitz`,
`exists_margin`, `exists_extension`) after removing the Wiener paths; they depend on Part C `Interaction`: instantiate with `K = ∇ green g`.
Verbatim copies without change in content: none of the ODE files (all carry noise or `Interaction`); the Torus files of section 1 are verbatim.

## 3. OneSided block (`Infra/OneSided.lean`, file `lean/OneSidedProofs.lean`)

All eleven statements were re-derived on paper (not only compared with `ONE-SIDED.md`); no STATEMENT_ISSUE.  Nothing can be copied: Parts A, C, D
contain no entropy tensorisation, Herbst argument, sequential-conditioning martingale or replacement proxy (Part A `Superadditivity`/`Pinsker`
and Part C `Gibbs.lean` `gibbs_le` are relative-entropy tools for the later blocks, not for this one).  Everything below is new; only Mathlib is used
(confirmed names in the file header).  Total about 2100 lines, 40 lemmas.

Truth checks (the hypotheses that matter):
* `psi_facts`: all five clauses verified, the last for `Λ ≥ 1` and all real `x` (cases `|x| ≤ 1`, `1 ≤ x ≤ Λ`, `x > Λ`, `x < −1`).
* `centered_facts`: needs `ν` a probability (`∫ c(x,·) = 0`, `r² ≤ ∫h²`); `c ≥ −2b` uses `h ≥ 0`, `r ≤ b`, `r̄ ≥ 0`; `∫∫c² ≤ 16v` is true (uniform in the row,
  OB3).  The Coulomb kernel is only bounded below, hence the shift `G + C₁` (OB4, centring unchanged) before applying `KernelData`.
* `restricted_martingale`: true for both signs of `lam` and any `n ≤ N` (even `n > N` only loses `q n ≤ 1`, not used here); the lintegral form needs no integrability.
* `remainder_expectation`: the bound `8n|lam|b` uses `n ≤ N`; the second moment `32 lam² v` is loose by 2 (exact constant `16`).
* `remainder_proxy`: `C = 480` universal; needs `|lam| b ≤ 1`, `n ≤ N`; `b = 0` degenerate case consistent (both sides `0`).
* `entropy_tensorisation`, `entropy_proxy`: require `0 < a ≤ Y` (log safe) and `s > 0` (the inequality `e^{sa} − e^{sb} ≤ s e^{sa}(a−b)` reverses for `s < 0`).
* `selfBounding_exponential`: OG2 needs `m = E F ≥ 0` (true) and `cA ≤ 1/2`; `A > 0`.
* `one_sided_exponential`: constants `c, C` depend on `Λ` only (OH3); `lam` of either sign is allowed because the restricted event is built into the integral.
* `negative_restriction`: only for `lam ≤ 0`; the claim is false for `lam > 0` (no upper bound on `centered`).
* `partition_estimate`: `C` after `(g, Cρ)`, before `ρ, N, s`; integrability is automatic for fixed `N` (BG bounded below); `1 ≤ ∫` is Jensen with `E BG = 0`; the
  `min(s², s^{3/2})` rate follows from OJ5 (small `s`), OJ6 (large `s`, `a = c'(1+s)^{-1/2}`) with `s₀` from OJ5 (`min (s²,s^{3/2}) = s²` for `s ≤ 1`).
  Quantifier hazard checked: `s₀` and `C` depend only on `(g, Cρ)` (via `green_bounds`, `green_split`, `smooth_B_lower` for the same `Cρ`).

| frozen | lemmas | new lines | risk |
| --- | --- | --- | --- |
| `psi_facts` | oa_psi_rational, oa_psi_basic, oa_psi_smooth_convex, oa_psi_deriv_sq, oa_psi_exp | 110 | no |
| `centered_facts` | ob_rowMean, ob_centered_basic, ob_centered_row, ob_centered_shift | 110 | no |
| `restricted_martingale` | oc_zStep, oc_one_step, oc_lintegral_snoc, oc_product_le_one | 180 | oc_product_le_one [R] (index bookkeeping with `Fin.snoc`) |
| `remainder_expectation` | od_remainder_bounds, od_sum_sq, od_expectation | 160 | no |
| `remainder_proxy` | oe_convex_diff, oe_centered_diff, oe_reverse_centering, oe_one_replacement, oe_remainder_proxy_explicit | 215 | oe_one_replacement [R] |
| `entropy_tensorisation` | of_chain, of_mixture, of_tensorisation_step | 330 | of_mixture [R] (perspective convexity / log-sum), of_tensorisation_step [R] |
| `entropy_proxy` | of_exp_coordinate, of_proxy_assembly | 150 | no |
| `selfBounding_exponential` | og_logmgf, og_ode_comparison | 170 | og_ode_comparison [R] |
| `one_sided_exponential` | oh_cauchy_schwarz, oh_exp_remainder, oh_assembly_constants | 90 | no |
| `negative_restriction` | oi_zStep_le | 40 | no |
| `partition_estimate` | oj_kernelData_green, oj_kernelData_short, oj_split_ae, oj_integrable_lower, oj_small, oj_large | 310 | oj_large [R] |

Order for writers: OA, OB, OI (independent, easy) first; then OC, OD, OE; OF and OG (independent of OC-OE) can be done in parallel; OH needs OC-OG; OJ last (needs the Green block).
Hint for OF2 (`of_mixture`): Gibbs' inequality route (docstring in the Lean file, about 60 lines, verified): with `m(x) = ∫Y(x,·)dν`, `M(y) = ∫Y(·,y)dμ`, `E = ∫∫Y`, `u log(u/w) ≥ u − w` for `u = Y`, `w = m M/E` and `∫∫w = E`.  No perspective function.

## 4. Equilibrium block (`Setting/Equilibrium.lean`, file `lean/EquilibriumProofs.lean`)

No STATEMENT_ISSUE.  One quantifier-order hazard (not an issue with the frozen statement): in `trap_equilibrium_example`, `β₀` is chosen before `ω = β^{-1/2}`, while the frozen
`potential_bounds` has `B` depending on `g = .trap ω`.  Since `green (.trap ω) = invRadius` does not depend on `ω`, the ω-uniform bound `|U| ≤ 2π C₀ + 1` (EF1) is proved directly.

Truth checks: `mu_probability` needs only `probabilityDensity` (negative values on a null set are harmless); `thermalNorm_facts` needs `β > 0` in the trap (shape not integrable for `β < 0`);
`potential_bounds` needs the density bound (without it `∫|∇G|ρ` can diverge); the identity `∇ρ̃ = βρ̃E` and the stationarity `β ρ̃ m (⟪E,w⟫ − ⟪w,E⟫) = 0` were re-derived with the signs of `E = −∇W + s∇U`;
`torus_equilibrium` holds for both signs and all `β`; `referenceFlow_facts` is true on the torus because `E` is lattice periodic (descent ED4), the density in `phaseLaw` is the INPUT `ρ`, equal to `canonicalRho` only a.e.;
`trap_equilibrium_example`: `ρ ≤ 2 maxwell 1` pointwise, `βω² = 1` makes `shape/maxwell 1 = e^{sβU}` exactly, contraction constant absolute.

| frozen | lemmas | source / change | new lines | risk |
| --- | --- | --- | --- | --- |
| `mu_probability` | ea_mu_univ | `ofReal_integral_eq_lintegral_ofReal` | 10 | no |
| `thermalNorm_facts` | ea_potential_measurable, ea_gaussian, ea_maxwell, ea_shape_bounds | Mathlib Gaussian; `fe_potential_sup` | 140 | no |
| `potential_bounds` | eb_force_continuous, eb_segment, eb_potential_c1 | new; Part A `kernelConv_logLipschitz` (trap special case); `gc_row_power` | 260 | eb_force_continuous, eb_segment [R] |
| `equilibrium_regular` | ec_canonical_rep, ec_canonical_c1, ec_canonical_bounds, ec_local_split, ec_potential_c2, ec_regular_assembly, ec_stationary | Part A `holder_fderiv_kernelConv`, `norm_iteratedFDeriv_two_kernelConv_le`; Part C `Torus/{Cutoff,Periodize,Coulomb}.lean` for the torus split; localisation by `Θ` | 450 | ec_local_split, ec_potential_c2 [R] |
| `referenceFlow_facts` | ed_E_lipschitz, ed_reference_exists_unique, ed_lift_invariance, ed_descent | Part A `exists_flow_of_lipschitz`, `flow_unique`, `continuous_flow`, `vlasovFlow_measurePreserving`, `map_withDensity_of_measurePreserving`; Part C `box_isAddFundamentalDomain` | 270 | ed_descent [R] |
| `torus_equilibrium` | ee_cell_mean, ee_canonical_one | `gc_cell_translate` | 50 | no |
| `trap_equilibrium_example` | ef_trap_potential_sup, ef_set_facts, ef_map_maps, ef_contraction, ef_assembly | Banach (`ContractingWith.exists_fixedPoint`); Part A `integral_rpow_norm_ball` | 290 | ef_contraction [R] |

Remarks.  (1) Part A's `kernelConv ω ρ = ∫ ρ(y) ω (x−y)/|x−y|³ dy` is for `ℝ³`, so the torus needs the localisation EC4 + `Θ`; the E2a doc's "cutoff kernel + smooth remainder" is that.  (2) The Hessian bound of Part A
(`norm_iteratedFDeriv_two_kernelConv_le`) is uniform in the density through `R + H₁ + ∫‖∇ρ‖`, which is why EC3 supplies `K₀, K₁` before `ρ`.  (3) Part A has no Schauder theorem; EF uses Banach in a weighted sup norm.

## 5. Order of work for the writers

Tier 0 (start immediately, mechanical copies, compile only; keep `module` format, change the namespace, replace Part C imports by E modules, create one prelude file):
1. `ThermalChaos/Infra/Torus/Prelude.lean`: copy from Part C `Limit/Kernel.lean` lines 414-520 (`latticeSub`, `latticeSub_countable`, `exists_unique_shift_Ico`, `exists_unique_shift_Ioc`, `box_isAddFundamentalDomain`, `measurableSet_box`) and from `Hierarchy/FluxKernel.lean` lines 20-60 (`cell_torus_eq`, `tile_lintegral`, `cell_norm_le`) and `Hierarchy/Weight.lean` (`lattice_norm_ge`, `exists_lattice_near`); `periods_countable`; adapt `Geometry.cell/lattice` to E's `cell`, `lattice` (definitionally equal sets).
2. Part C `Infra/Torus/{Cutoff,FourierModes,Periodize,FourierCoefficients,FourierInverse,Coulomb}.lean` (1149 lines): the import `VPFPChaos.Occupation.GeneratorBound` of `Cutoff.lean` and `VPFPChaos.Setting.Kernel` of `FourierModes.lean` must be replaced by `Mathlib` imports (the proofs only need `CoulombCutoff.Pos` which E already has); `Periodize.lean` imports `Hierarchy.FluxKernel`, replaced by the prelude.  The closure of proofs is not machine-checked here (Part C files are `module` files, proof bodies are hidden from `#print`): the first compile will list any missing name; each is at most a 30-line lemma from the files named above.
3. Part C `Setting/Oddness.lean` (555 lines; imports `Limit.Kernel` and `Mathlib...DivergenceTheorem`): needed for `const_of_periodic_lap`, `int_Gsq_zero`, `Gsq_zero_of_int`, `lap_eq_sum_basis` (GB1, GB2, GB6, GE4).  Copy the whole file, rename the namespace, delete what depends on Part C `Interaction`.
4. Part C `Setting/Sanity.lean` lemmas `wrap_mem_cell_torus`, `wrap_sub_mem_lattice_torus`, `wrap_eq_self_of_mem_cell_torus`, `wrap_wrap_torus` (copy the four statements and proofs only; the rest of that file depends on the Part C main statement).
5. Part C `Limit/Kernel.lean` `kernel_bounds_torus`, `K_near_bounds`, `fderiv_K_add_period_torus`, `integral_dper_rpow_near`, `integral_truncPow_torus`, `integral_truncPow_whole`, `dper`, `truncPow`: they carry `Interaction`; port by specialising `ε c = 1`, `g = torusGreen` (cover `green_bounds` clauses 4-5 and `gc_row_power`).

Tier 1 (independent, small, can run in parallel): GA (geometry_facts), OA/OB/OI (psi, centred kernel, negative restriction), EA (Gaussian, `mu_probability`), FA/FB (local existence, lifetime facts), GF4/GF5 and `smooth_B_lower`, FE5/FE6 (`B_correction`), EE (`torus_equilibrium`).
Tier 2: GB (GB1, GB2 first; GB3 [R] by the best writer; GB4-GB7), GC, GD, GE, then `green_bounds`, `green_split`; OC, OD, OE, OF, OG, OH in that dependency order; FC, FD (needs GA4, GC); EB, EC (needs EB, Green).
Tier 3 (after the Green block): GF1, GF2 [R], OJ, ED, EF.
Risky items to give to the strongest writer, with a fallback mathematician (the auditor) on call: GB3, GD1, GE4, GF1, GF2, FC3, FC5, FD1, FD5, FD9, FD10, FE10, OF2 (now the Gibbs-inequality route), OF3, OG2, OJ6, EB1, EB2, EC4, EC5, ED4, EF4.
Every file: `#check` all quoted Mathlib/Part A/Part C names first (names in the docstrings were confirmed for the Mathlib items listed in section 0 and the Part A items printed by the survey, not for Part D/Part C items not marked verified).

## 6. Summary of sizes

Green about 2100 lines, Flow about 2000, OneSided about 2100, Equilibrium about 1500 new lines, plus about 1150 + 555 + 100 lines copied from Part C.  Statement files: 32 + 38 + 38 + 26 compiled `sorry` theorems (plus a few helper definitions).

## 7. Review by the chief, 2026-12-24: approved, with one shorter route

All four statement files are approved as auxiliary statements. `ec_potential_c2` (EC5) has a shorter route, which needs neither the cutoff `Θ` nor the Hölder estimates of Part A:
1. By the frozen `potential_bounds`, `∇U(x) = ∫ ∇G(x-y) dμ(y)`.
2. By EC4, `∇G = ∇Gs + P(∇N_χ)` off the singular set, and `∇N_χ ∈ L¹(ℝ³)` has compact support (`|∇N_χ| ≤ C |z|⁻²`).
3. So `∇U = (∇Gs) * μ + (∇N_χ) * ρ̃` with `ρ̃ = extend g ρ` (torus: `gb_per_unfold`). The first term is smooth with bounded derivatives (differentiation under the integral, finite measure).
4. The second term is `x ↦ ∫ ∇N_χ(z) ρ̃(x-z) dz` with `ρ̃ ∈ C¹`, `‖Dρ̃‖ ≤ L`: `hasFDerivAt_integral_of_dominated_of_fderiv_le` with the bound `L |∇N_χ|` gives a derivative `∫ ∇N_χ(z) ⊗ Dρ̃(x-z) dz`, continuous by dominated convergence, of norm `≤ ‖∇N_χ‖₁ L`.
This gives `U ∈ C²` and `‖D²U‖ ≤ K (L + 1)`, about 80 lines.

Second shorter route (chief, 2026-12-24), GF1 `gf_trap_form_nonneg`: no Gaussian subordination. By scaling and rotation `∫ |x-z|⁻² |y-z|⁻² dz = C |x-y|⁻¹`
with some `0 < C < ∞` (the value is not needed), hence the form is `C⁻¹ ∫ (∫ |x-z|⁻² M(x) dx)² dz ≥ 0` by Fubini.
