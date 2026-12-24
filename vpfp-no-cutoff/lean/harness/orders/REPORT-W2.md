# dot W2 report

## 2026-12-24 — `29fa7ab2`, `489fd76a`, `d1199f76`, `5e6706a2` — Part D convex-analysis interface closed

- **PROVED**: `DeterminantPowers.lean` (scalar power and mass estimates), `HessianAction.lean` (uniqueness of slope expansion and almost-everywhere positive semidefiniteness of smooth Hessians), and `DeterminantIntegrability.lean` (exact `determinant_integrability`). The bounded ball truncations of the determinant power have a common mass bound by the Hessian lower bound, the trace–determinant inequality, and Fatou. Monotone convergence removes both truncations. Zero truncation mass is handled separately; no assumed determinant integrability.
- **CONNECTED**, `Infra/Convex.lean`: replaced the final placeholder with the checked proof, without changing the statement. The pinned package build passed, and all 22 public theorems audit to exactly `[propext, Classical.choice, Quot.sound]`.

## 2026-12-24 — `0f0c9227`, `e8f7c939`, `dbff4c85` — X4 smooth Hessian approximation

- **PROVED**, `MollifierHessian.lean`: fixed-kernel Hessian formula, localized error comparison, and affine change of scale. `fixed_convolution_hessian_bound` uses a local 600,000-heartbeat allowance.
- **PROVED**, `MollifierQuadratic.lean`: a centered kernel preserves the Hessian of an affine quadratic, with only an additive constant in the mollified function.
- **PROVED**, `SmoothApprox.lean`: `smooth_hessian_approx`, exactly the frozen statement. Each test is convex, smooth, 1-Lipschitz, and has a globally bounded Hessian. The quadratic remainder on the fixed unit ball gives convergence after cancelling the two powers of the smoothing scale. All three audited results use only `[propext, Classical.choice, Quot.sound]`.
- Next: `determinant_integrability` by the density comparison, trace–determinant inequality, and Fatou.

## 2026-12-24 — `b052fcb4` — X4 mollification infrastructure

- **PROVED**, `Mollifier.lean`: the normalized compactly supported smooth unit kernel and its rescaled averages, including `mollify_convexLip` and `mollify_smooth`. The two theorems audit to `[propext, Classical.choice, Quot.sound]`.
- **OPEN**, `smooth_hessian_approx`: next establish the uniform Hessian bound and convergence by the second-order expansion and the fixed-kernel convolution derivative formula.

## 2026-12-24 — `a41667ab` — X3 Hessian density lower bound

- **PROVED**, `DensityHessian.lean`: `density_hessian_lower` has the frozen statement. Divide the slope-volume comparisons by the positive finite ball volume, apply Lebesgue differentiation, and send the determinant slack to zero. `mapMatrix_posSemidef` and `det_mapMatrix` identify the determinant and its sign. All three use only `[propext, Classical.choice, Quot.sound]`.
- Team A connected the two earlier X3 proofs and proved `determinant_widths`. Next: `smooth_hessian_approx`, then `determinant_integrability`.

## 2026-12-24 — `0bce2de8`, `061b0178` — X3 quadratic expansion and local volume

- **PROVED**, `ProxTaylor.lean`: `RepulsiveChaos.ConvexProof.subgradient_ae_expansion`, with the frozen statement. The residual along each line is absolutely continuous. Its derivative is bounded by the slope error almost everywhere, by the supporting inequality and the scalar derivative at a local minimum. Axiom audit: `[propext, Classical.choice, Quot.sound]`.
- **PROVED**, `SlopeVolume.lean`: `RepulsiveChaos.ConvexProof.slopeImage_volume_bound`, with the frozen statement. Use a closed thickening of the compact linear image of the unit ball and continuity of volume; the same Haar formula covers zero determinant. Axiom audit: `[propext, Classical.choice, Quot.sound]`.
- Team A's interface split is on main. The two new proof modules are ready to connect; this checkpoint does not edit the interface containing the remaining open proofs. Next I am working on `density_hessian_lower` and `smooth_hessian_approx`, then their application to `determinant_integrability`. `determinant_widths` is independent.

## 2026-12-23 — `5ca94dcf` — X3 almost-everywhere first order

- **PROVED**, `ProxExpansion.lean`: `subgradient_ae_first_order`, with a symmetric nonnegative map and a uniform estimate over all nearby supporting slopes. Standard axiom audit: `[propext, Classical.choice, Quot.sound]`. Symmetry is inherited from the inverse proximal derivative; positive semidefiniteness follows by the monotonicity of supporting slopes.
- The exact `subgradient_ae_expansion` still needs the radial quadratic estimate; work proceeds on that and the local volume bound.

## 2026-12-23 — `e38f7d75` — X3 uniform first-order estimates

- **PROVED**, `ProxExpansion.lean`: `proximal_lift_local` and `proximal_inverse_expansion`, both using only `[propext, Classical.choice, Quot.sound]`. First, compactness of the image of the bounded marks outside a neighborhood controls all nearby supporting marks simultaneously. Then inversion of the local derivative transfers its remainder bound to the supporting slopes, uniformly over the whole subdifferential.
- Next: combine these with almost-everywhere regularity and proximal symmetry, derive the quadratic expansion, and then prove the local volume bound.

## 2026-12-23 — `cecb5f0d` — X3 proximal symmetry

- **PROVED**, `ProxSymmetry.lean`: `prox_fderiv_symmetric`, audit `[propext, Classical.choice, Quot.sound]`. The proximal map is the gradient of the scalar function obtained by maximizing the affine score minus the convex energy and its quadratic penalty. Testing the optimizers at both data points gives a derivative remainder bounded by `‖u‖²`. Symmetry is then the general second-derivative symmetry theorem, so no line-integration around a parallelogram is needed.
- This is an auxiliary step toward the exact X3 subgradient expansion; that statement is still open.

## 2026-12-23 — Part D resumed: X2 and the first X3 lemmas

- **PROVED** `e2ed62ca` (`SlopeLimit.lean`), `30f2ee2d` (`NormalizedCompact.lean`), `c009ca94` (`AtomicLaw.lean`), and `077bd69e` (`DensitySupport.lean`): the closed-ball density-support estimate and the slope-image upper limit. Finite measurable approximations of the identity give the atomic laws; local uniform compactness and the closed support graph pass the mass bound to the limit.
- **PROVED** `ab79e93c` (`Proximal.lean`) and `2088c281` (`ProxRegular.lean`): `prox_exists` and `proximal_regular_ae`. At differentiability points the support slope is unique. The nondifferentiability set has null Lipschitz image by Euclidean Hausdorff measure, and the differentiable singular set has null image by the zero-Jacobian lemma.
- All four main declarations in `RepulsiveChaos.ConvexProof` match the given statements and audit `[propext, Classical.choice, Quot.sound]`. The already checked helper imports were retained.
- The proposed move into `Infra/Convex/Defs.lean` and rewiring of the frozen interface are held back: `Infra/Convex.lean` still contains the original unfinished X3–X5 placeholders and is not a finished file. Only the separate checked proof files were pushed; the shared interface remains unchanged.
- Next: X3 uniform subgradient expansion and quadratic expansion, then local volume and the remaining determinant estimates.

## 2026-12-23 — `c0b8f7ba` — E8 path bound; Part C assignment complete

- **PROVED**, `Endgame/PathBound.lean`: `path_bound_part_of` (from the good-stop statement) and `path_bound_part` (discharging that input using the checked exit estimates for both signs). Exact blueprint statement; no extra hypotheses and no heartbeat override. Both axiom audits: `[propext, Classical.choice, Quot.sound]`.
- The path error combines the comparison block entropy and the switching cost: when `k/N^(1/3) ≤ 1`, the switching cost at scale `k/N^(1/3)` is at most its square root. Otherwise use the trivial total variation bound. Small particle numbers are covered by increasing the constant.
- Part C assignment is complete. Next, Part D `Infra/Convex` as directed.

## 2026-12-23 — E8 occupation costs

- `fbcf4946`, `Endgame/Close.lean`: exposed the existing shell-crossing integrand and added a reusable Markov bound and the summation of pair-reaching probabilities. This reuses the pathwise crossing, including a first hit at the global stop.
- `c5291d9d`, `Endgame/Inner.lean`: factored the diagonal/off-diagonal count and proved its integrated version by joint measurability and Tonelli. No change to the uniform E3 conclusion.
- `74fca104`, `Endgame/Integrand.lean`: exposed the already checked integrability of the instantaneous inner-cost observable.
- **PROVED** `3b3278b6`, `Endgame/Note.lean`: `labels_bound_note`, `inner_bound_timeint`, `calA_bound_note`. Exact blueprint conclusions, with no extra hypotheses. Audit for all three (including their helpers): `[propext, Classical.choice, Quot.sound]`; no heartbeat override. The improved shell occupation bounds the hitting cost; the integrated diagonal terms use pair occupation, while off-diagonal terms use the E3 triple estimate. The generic Gronwall step now yields exponent `2/3`.
- Next: final E8 assembly `path_bound_part` with the checked good stop for both signs, then Part D.

## 2026-12-23 — `b2ca9a5d` — E5 complete

- **PROVED**, `Endgame/CalA.lean`: `calA_bound`, with the exact blueprint conclusion and no extra hypotheses; the comparison facts are taken directly from `Endgame/Comparison.lean`.
- **PROVED** reusable `CompSetting.calA_source_gronwall`, from Fubini and the time integrability of the drift. The source need only satisfy its bound after time integration, as required for E8. Both this theorem and the coarse bound audited `[propext, Classical.choice, Quot.sound]`. No heartbeat override.
- Next: the `comp_block_tv` specialization of Team A’s `comp_block_of_calA`, then E8.

## 2026-12-23 — `6cce6f6` — E5 drift estimate

- **PROVED**, `Endgame/Integrand.lean`: `integrand_cost_bound` and `integrand_bound`, audited `[propext, Classical.choice, Quot.sound]`. The latter has the blueprint conclusion with the same three E2 hypotheses as E4. No heartbeat override.
- The generic estimate keeps the expected removed-label count and expected inner-field square as separate nonnegative costs. The E3 estimates specialize them for the coarse bound, while the occupation estimates can be substituted after time integration.
- Under the new division of work, W2 has not edited `Endgame/Block.lean`. The common-submeasure proof of `switch_cost` is available if useful: restrict the sample law to the event `T < ζ` and all first `k` labels active, push that restriction forward by either path map, and use `tvDist_of_ge/le` through the common submeasure.

## 2026-12-23 — `f255e893` — E4 centered force

- **PROVED**, `Endgame/Integrand.lean`: `CompSetting.likelihood_transfer` and `Y_second_moment`, with the exact E2 hypotheses `delta_good`, `comp_eq_original` (for the second estimate), and `comp_entropy_time` supplied as conditional inputs until Comparison is merged. Both audited `[propext, Classical.choice, Quot.sound]`; no heartbeat override.
- The comparison map uses an a.e.-equal measurable version for entropy and integration. On the active labels, the original good row bound survives torus wrapping; thinning and likelihood transfer then give the stated moment. The auxiliary exceptional probability `C N^{-10}` is absorbed into `N^{-9}` by increasing the threshold for `N`.
- Next: E5 force decomposition and Gronwall, factoring out the label and inner-force costs as reusable inputs for the E8 improvement.

## 2026-12-23 — `059c02c6`, `b4945222` — E3 complete

- **PROVED**, `Endgame/Inner.lean`: `inner_bound`. Expand the square after the triangle inequality; the pair-dual estimate covers the diagonal and the triple-dual estimate covers distinct partners. The number of off-diagonal terms leaves one factor of `N` after normalization. The global stop remains inside each expectation.
- **PROVED**, `Endgame/Bias.lean`: `bias_bound`. The density is restricted to the cell using its support, and its `L¹` norm is one. Absolute integrability justifies subtracting the convolutions. The near-field bound gives the exact exponent.
- Both match the blueprint, with no additional assumptions or heartbeat overrides. Axiom audit: `[propext, Classical.choice, Quot.sound]`.
- Next: likelihood wrapper and `Y_second_moment`, then E5–E6 and the newly assigned E8. Keep the Gronwall inputs reusable for the improved E8 sources.

## 2026-12-23 — `da613db` — E3 reach and label count

- **PROVED**, `Endgame/Close.lean`: `pair_reach_bound`, `mAct_le_reach`, and `labels_bound`. Exact blueprint conclusions; no additional assumptions. Axiom audit for all three: `[propext, Classical.choice, Quot.sound]`. No heartbeat override.
- A full radial shell crossing costs at least (b) in time-integrated relative speed, from the position increment and the Lipschitz distance to the periods. The crossing endpoint may equal the global stop, and is omitted in the integral. Tonelli, the shell dual bound, and Markov give the dynamic contribution. Compactness gives attainment of each finite cutoff time; for the expectation, a countable dense time set and rational slack establish measurability of the closed cutoff event.
- Next: `inner_bound`, `bias_bound`, then E4–E6 in order.

## 2026-12-23 — `da85a728`, `e3a40ae7` — E3 initial close pairs

- **PROVED** at `2293c98c`: `Endgame.shell_crossing_interval`, the continuous-radius crossing from 2b to b. Axiom audit: `[propext, Classical.choice, Quot.sound]`. The subsequent pathwise cost can use the Lipschitz bound on the distance to the period lattice rather than differentiating that distance.


- **PROVED**, `Endgame/Close.lean`: `Endgame.initial_pair_close` with
  the given `CompSetting` statement and explicit parameters. Its raw
  product-law helper is `Stops.initial_phase_pair_probability` in
  `Stops/Initial.lean`. Both axiom audits:
  `[propext, Classical.choice, Quot.sound]`.
- The law `S.P` is projected to the untransformed i.i.d. initial points
  using `toSp_measurePreserving`. The estimate uses the L2 spatial
  marginal proved for the initial discard, with no cutoff at (s=1/2\)
  needed in the raw bound.
- Next: `pair_reach_bound`, then the deterministic count and
  `labels_bound` in group E3.


## 2026-12-23 — `c6a5378a` — priority returned to Part C

- **PROVED**, `Endgame/Likelihood.lean`: `likelihood_transfer`,
  setting-independent. The inputs are a probability law, a measurable position
  map, and a nonnegative real upper bound on its marginal entropy. Substitute
  the blueprint's (\mathcal{A}(t)/(4\sigma)\) using `comp_entropy_time`
  when `CompSetting` lands. `#print axioms`:
  `[propext, Classical.choice, Quot.sound]`.
- Part D X1 is merged: `Support` (`d90301b4`), `AtomicDual` (`1fe9357e`),
  `AtomicMass` (`0bd06af6`), and `AtomicSupport` (`6c331071`). The target
  statements and also `slopeImage_compact` were audited to standard axioms.
  Per the new order no further convex modules were published. Checked local X2
  proofs are preserved for when Part D reopens.
- Next: `Close` (initial pairs, shell crossing and counting) when the
  shared Endgame setting is available.


## 2026-12-23 — `66e3dbc2`, `b16f72bf`, `3a880bfb` — Part C extension complete

- **PROVED**, `Stops/Potential.lean`: `potential_on_Aset` with the
  now-frozen `2 ≤ N` hypothesis. `g_lower_bound` and
  `potential_separated` are unchanged. All three: `#print axioms`
  `[propext, Classical.choice, Quot.sound]`. Team A has merged group P.
- **PROVED**, `Stops/Initial.lean`: `initial_discard`, `initial_speed`,
  `initial_matching`, unchanged statements. All three: `#print axioms`
  `[propext, Classical.choice, Quot.sound]`. The global exponential
  velocity moment and bounded phase density give finite spatial Lp norms
  by velocity Hölder. Spatial L2 and L3 with the symmetric ball kernel
  give the exact pair and triple volume powers; L6 and the local
  Coulomb majorant give a uniform mean for the row Chernoff estimate.
- **PROVED**, `Endgame/KernelIntegrals.lean`: `shell_integral`,
  `inner_integrals`. Both: `#print axioms`
  `[propext, Classical.choice, Quot.sound]`. The two statements
  use explicit parameters instead of `CompSetting` as ordered:
  `0 < l0`, `0 ≤ κ`, `κ*T ≤ log 2`, `t ≤ T`, and
  `2*I.c*l0 ≤ 1` only for `inner_integrals`. The constants come
  before N and the time parameters. The shell uses (N_0=1\);
  the inner bounds use (N_0=2\). The lifted torus has a summable
  weight over cells, and only the mutual potential of the two
  partner labels costs the extra (N^{1/256}\).
- Next: Part D, `RepulsiveChaos/Infra/Convex/*`. Proof modules use
  `RepulsiveChaos.ConvexProof` so that the frozen interfaces can remain
  untouched until Team A links the checked proofs.


## 2026-12-23 — `190660ff` — Part C stop potential

- **PROVED**, `VPFPChaos/Stops/Potential.lean`: `g_lower_bound` and
  `potential_separated`, as stated in STOPS P1/P2. Each `#print axioms`
  reports `[propext, Classical.choice, Quot.sound]` (Lean 4.37.0).
- **STATEMENT_ISSUE**, `potential_on_Aset`: for the attractive whole-space
  potential take `N = 1`, `k = 2`, `A = 3`, and two positions at distance
  `δ ∈ (0,1)`. Then `Lg 1 = 0`, `rStarE 1 (-1) = 0`, `Dd 1 = 1`,
  and both rows have sum 2; with two labels the matching condition is automatic.
  Thus this configuration belongs to `Aset`. Its negative potential is
  `2c/δ` while the asserted upper bound is `4 Cg`. No fixed `Cg` works.
  Recommend adding `2 ≤ N` (or `k ≤ N`, which makes the `N = 1` case
  pair-free). The frozen statement was not changed.


## 2026-12-23 — proof commit 8e395a5

- **PROVED** `Occupation/GradientBound.lean`: `occ_gradient_star_bound`,
  the second weighted bound in `OccStar`, with both signs and for
  every fixed positive width multiplier and amplitude.
- The inner velocity derivatives are explicit. For the outer
  derivative the available angular estimate with exponent `7/8`
  suffices: the soft reciprocal adds `1/16`, so the spatial
  exponent after transverse integration is `754/255 < 3`.
- `#print axioms` for the combined bound, its inner and outer
  integrals, and both pointwise gradient bounds returned
  `[propext, Classical.choice, Quot.sound]`. No raised heartbeat
  limit. The generator bound, `occStar_holds`, and torus potential
  existence remain **OPEN**.

## 2026-12-23 — proof commit 4205d0c

- **PROVED** `Endgame/Columns.lean`: `force_decomposition'`.
  Team A's `K_neg` in `Setting/Oddness.lean` gives equal norms for
  reversed far-kernel entries, including both zero entries below the
  cutoff. The existing row assumption therefore supplies the column
  assumption with the same constant.
- This discharges the deferred column input, retaining only the
  already approved `0 < D` and `0 ≤ b` additions to the original
  blueprint. `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
  No raised heartbeat limit.

## 2026-12-23 — proof commit 6c45ffa

- **PROVED** `VPFPChaos/Occupation/ValueBound.lean`:
  `occ_value_star_bound`, the first weighted bound in `OccStar`, for
  both signs. This estimate holds for every fixed positive width
  multiplier and amplitude, and for every positive `h ≤ 1/4`. In the
  original regime take `N_0` large enough that `Dd N ≤ 1/4`.
- The inner bound separates the ball integral and the Gaussian velocity
  moment. For the outer bound the same transverse Gaussian fiber
  integral works with an effective velocity temperature, preserving
  the signed radial factor. The angular integral is uniform in the
  width and radial coefficient.
- `#print axioms` for the first bound and its inner, outer, and
  two-term combination lemmas: `[propext, Classical.choice, Quot.sound]`.
  No raised heartbeat limit. The gradient and generator bounds, hence
  `occStar_holds`, remain **OPEN**.

## 2026-12-23 — proof commit 299e9af

- **PROVED** `VPFPChaos/Endgame/Thin.lean`: `thin_inequality` and
  `thin_exp_bound`. Both declaration heads match the frozen blueprint
  after making the section argument `I` explicit.
- The conditional proof uses the exact active-label mean, Jensen's
  inequalities, finite row/column recentering, and the bad-cloud bound.
  The unconditional proof reuses the signed matching estimate. For
  the pair moment, layer cake in inverse-radius coordinates gives the
  cutoff-scale volume bound; symmetry and the density square estimate
  avoid a periodic difference-density lemma.
- `#print axioms` for both statements, `thin_mean_row`,
  `thinLawOn_entry_mean`, and `thinLawOn_ae_support` returned
  `[propext, Classical.choice, Quot.sound]`. No raised heartbeat limit.
- Next: the three `OccStar` weighted bounds. Team A owns `g_neg` and
  `K_neg`; after their merge W2 will discharge the column hypothesis
  in `force_decomposition'`. Torus existence remains **OPEN**.

## 2026-12-23 — proof commit ac08648

- **PROVED** `VPFPChaos/Endgame/IidQ.lean`: `iid_Q_bound` and
  `Vfun_bounded`, exact blueprint statements. The row tail uses the
  near-cutoff Hölder integral, a conditional product Laplace estimate
  with the diagonal kept, and a Chernoff union bound. A single term
  of the exponential series gives the numerical polynomial tail.
  The `#print axioms` outputs for both and `iid_Q_row_mean`,
  `measurable_Mmat`, `measurableSet_GoodM` were all
  `[propext, Classical.choice, Quot.sound]`.
- Local `maxHeartbeats 900000` only on `iid_Q_bound`. No changed
  hypotheses or proof conclusions. The two thinning inequalities
  remain **OPEN**.

## 2026-12-23 — proof commits 0ff6683, b7fd595

- **PROVED** `Occupation/Profile.lean`: the exact profile and `OccStar`
  predicate, `occ_qy_nonneg_mul_le`, `occCut_eq_one`, `occCut_eq_zero`,
  `occPsi_nonneg`, `occPsi_eq_zero`, and `occPsi_contDiffOn`.
  **OPEN**: the three weighted bounds and `occStar_holds`.
- **PROVED** corrected `Endgame/Columns.lean`: `force_decomposition`
  with the approved `0 < D`, `0 ≤ b`, and explicit column bound.
  **OPEN**: discharge that column input in the application. For general
  torus parity, `g(x)-g(-x)` is already smooth on the small ball: it
  equals the difference of the smooth remainders, including at zero.
  Periodicity transports this to lattice points. Coordinate cube
  integration of the divergence of `u ∇u`, then periodic face
  cancellation, gives rigidity. This still needs coordinate transport,
  derivative/Laplacian and cube-integration infrastructure beyond the
  short proof budget; use the approved explicit column input meanwhile.
- Both files: every audited `#print axioms` returned
  `[propext, Classical.choice, Quot.sound]`; no raised heartbeats.

## 2026-12-23 — proof commits bce2da2, 6c12eaa

- **PROVED** `Endgame/DefsForce.lean`: all twelve exact definitions
  (`PosLaw`, `KD`, `KbD`, `hD`, `Yvec`, `assignLaw`, `thinLaw`,
  `Mmat`, `Mone`, `GoodM`, `Vfun`, `QiP`). The previous missing-input
  note is superseded by the updated W2 orders and this file.
- **PROVED** `Endgame/Transfer.lean`: `transfer_small`,
  `particle_klDiv_le`, `particleLaw_symmetric`, `block_variance` and
  `blockAvg`, unchanged. For data processing use a single measurable
  representative with respect to the sum of the two product laws.
  In the variance proof use the centered product as one bounded
  two-block test. Both files: every named `#print axioms` returned
  `[propext, Classical.choice, Quot.sound]`; no raised heartbeats.

## 2026-12-23 — proof commit 2545bdc

- **PROVED** `VPFPChaos/Endgame/Columns.lean`: `deleted_columns`.
  `#print axioms`: `[propext, Classical.choice, Quot.sound]`. Exact
  statement; proof applies the row bound before exchanging the finite
  sums and applying the column bound. No raised heartbeat limit.
- **OPEN / STATEMENT_ISSUE**: `force_decomposition`; see below.

## 2026-12-23 — proof commit 173dacd

- **PROVED** `VPFPChaos/Endgame/Arith.lean`: `gronwall_source`,
  `exponents` (and exact blueprint definitions `bR`, `d0`).
  `#print axioms` for all four: `[propext, Classical.choice, Quot.sound]`.
  No statement or paper conclusion changed. Instead of an a.e. integrating
  factor, the proof uses the existing integral Gronwall lemma on
  `C1 * R + ∫₀ᵗ C1 * u`, with a bounded continuous extension in time.
  No raised heartbeat limit.

## 2026-12-23 — preflight against main 49f882e

- **OPEN / STATEMENT_ISSUE — `force_decomposition` (E4).** The given
  statement permits `b < 0` and `D = 0`. Then it allows lattice
  coincidences on active rows and `KD = K` on the lattice. In the torus
  `Interaction`, the lattice values of `K` are completely unrestricted.
  Fix the off-lattice data of a periodic Coulomb interaction, take a unit
  vector `e`, and set the lattice values `K(n e₁) = n e` and
  `K(-n e₁) = 0` for integers `n ≥ 1`, with `K(0) = 0`.
  For each `N ≥ 2`, put `N-1` active labels at `0` and the one
  deleted label at `-N e₁`. Take `b = -1`, `D = 0`,
  `E = h = 0`, `A1 = 1` and `Bb = Bh = 0`.
  All row sums are at most one; the inner term and `Yvec` are zero.
  The left hand side is `N-1`; the right hand side is `C`.
  Recommendation: require `0 ≤ b` or `0 < D` to remove this
  counterexample, and make available the intended column bound for the
  truncated kernel, either explicitly or using the evenness of the
  periodic potential off the lattice. No statement changed.
- **OPEN — shared inputs.** On this main snapshot, `KD`, `KbD`
  (E3) and `PosLaw` (E0) appear only in the blueprint.
  Recommendation: Team A publish their exact definitions for W2 to
  import. Until then W2 will not duplicate them or define alternatives;
  the affected items are the kernel-dependent E4 definitions,
  `iid_Q_bound`, `Vfun_bounded`, `thin_inequality`, and `thin_exp_bound`.
- **OPEN — torus existence route (before proofs).** Choose the
  periodised radial cutoff `g₀ = ε c χ(r)/r` with support radius
  smaller than half a period. Its smooth off-lattice Laplacian is the
  periodisation of `ε c χ''(r)/r`, which is zero near the lattice.
  In polar coordinates the integral of this smooth part over the cell
  is `4π ε c ∫ r χ''(r) dr = 4π ε c`. For the smooth mean-zero
  remainder source `F = 4π ε c - Δg₀` off the lattice, divide each
  nonzero Fourier mode by `-4π² |k|²`; repeated periodic integration
  by parts gives summability with every derivative. Add the real part
  of the resulting smooth periodic function to `g₀`, subtract the
  cell mean, and set `K = -∇g` away from the lattice.
  Recommendation: this cutoff/Fourier route rather than Ewald, to
  avoid formalising small-time heat-kernel estimates at the lattice.

### Occupation generator and full statement checked

- `Occupation/GeneratorBound.lean` at `f9e6da40a1ede8f5b375dd5598a31a5d0b8afe6d` proves
  `occ_generator_star_bound` and the frozen `occStar_holds : OccStar`.
  The cutoff transition has the favourable sign outside a shrinking
  velocity strip. On the outer shell, the proof separates the
  integrable radial power from the term with the narrower longitudinal
  strip; on the inner shell it integrates diffusion, mutual drift,
  the cutoff transition, and the remaining low-velocity source.
- Pinned Lean 4.37 replay passed. Both final declarations depend only on
  `propext`, `Classical.choice`, and `Quot.sound`. No statement changes.
- The periodic Coulomb potential remains open; proceeding with the
  previously approved cutoff/Fourier construction.

### Torus construction: cutoff kernel checked

- `Infra/Torus/Cutoff.lean` at `4c04bf7c4c6321396d1f184ad98764bc11511fbd`
  proves integrability of the cutoff Newton kernel, identifies its
  classical Laplacian off the origin with a globally smooth compactly
  supported source, and computes that source's total mass as `4π`.
  The statements were replayed with the pinned Lean 4.37 toolchain
  and have only standard axioms. Periodization and Fourier inversion
  are still needed for the full torus witness.

- `Infra/Torus/Periodize.lean` at `b10c4a09dfacba9fb3acadb79b74ce552c05d476`
  proves periodicity, local smoothness and commutation with the ordinary
  Laplacian, and preservation of the integral from the cover to the unit
  cell (whose volume is exactly one). The four audit declarations,
  including integrability on the cell, use only standard axioms.

- `Infra/Torus/FourierModes.lean` at `4f0b82c0eed47d04c76132b709e82b27fe63eb1f`
  identifies the lifted characters with Mathlib's product-torus
  characters and proves the exact Laplacian eigenvalue and uniform
  bounds for every derivative. All four audited statements use only
  standard axioms.

- `Infra/Torus/FourierCoefficients.lean` at `cee4879042089abc3c2b46aa78146141a76fac58`
  descends the periodized source through the product-circle quotient
  and identifies its exact Fourier coefficients as samples of the
  Euclidean Fourier transform of the smooth, compactly supported
  source. Both identities are checked with standard axioms. This
  supplies arbitrary decay via Mathlib's Schwartz transform.

- `Infra/Torus/FourierInverse.lean` at `a3cc374bc5429a1556d691a2b00104299a87a632`
  uses lattice summability and Schwartz decay to justify differentiation
  of the correction through every order. It proves that its ordinary
  Laplacian is `4π - periodize localSource` and that the correction is
  periodic. The four audit declarations use only standard axioms.

### W2 Part C task complete

- `Infra/Torus/Coulomb.lean` at `434fe33861f2c504752ce64341684c64011e289a` proves
  `VPFPChaos.Torus.exists_torus_interaction` for each strength and noise
  level strictly greater than zero and each sign. The construction gives
  a smooth periodic potential off the lattice with the required
  Coulomb singularity, constant off-lattice Laplacian, zero cell mean,
  and force equal to minus its gradient. The pinned Lean replay uses
  only `propext`, `Classical.choice`, and `Quot.sound`.
- `occStar_holds` was replayed together with the torus witness and still
  has only the same standard axioms. No remaining W2 Part C proof debt
  is recorded. Historical open entries above are superseded by the
  checked commits and the approved column-bound resolution.

## 2026-12-24: Part D, Long/Endgame (EG1–EG14 and D16)

- `c90da02`: logarithmic absorption with unit prefactor (EG10).
- `21c453d`: dimensional identities and block work rescaling (EG12–EG14).
- `eb440cd`: speed scale, fast/long splitting and the excursion supremum (EG7–EG9).
- `09e858c`: exact tent mass, additive perturbation, and eventual negative limit (EG3–EG5).
- `643b69f`: D16 assembly with the prefix estimate, growing work and removable
  work exposed as separate hypotheses.
- `3ab648c`: rescaled occupation count and negative tent budget (EG1, EG2, EG6).
- `c7b9e59`: combine the two level bounds using the same fast threshold,
  then absorb the logarithms by the strict gap `sigma / 2 < delta / 4` (EG11).

The new helper declarations above were built with Lean 4.37.0 and audited
with only `propext`, `Classical.choice` and `Quot.sound`. No edits to
`Long/Affine*` or `Long/Observations.lean`.

Final connection: `f33f332` closes the three frozen proof bodies in
`Long/Endgame.lean`. Their statements are byte-for-byte unchanged. Pinned
`lake build +RepulsiveChaos.Long.Endgame` and the axiom audit passed:
`negative_from_occupation` has only standard axioms. The
`prefix_input_from_occupation` wrapper inherits `sorryAx` from the
open library theorem `long_passage_bound`. The `block_work_rescaled`
wrapper inherits that dependency and the open `growing_work_bound`
and `removable_work_bound` inputs. No new `sorry` was introduced; the
corresponding parametric assemblies are standard-axiom only.
