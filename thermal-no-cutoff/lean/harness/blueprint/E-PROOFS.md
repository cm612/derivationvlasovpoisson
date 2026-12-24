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
