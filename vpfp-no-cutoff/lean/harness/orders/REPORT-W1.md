# W1 report — Part C, forward equation


## 2026-12-23 — Part D F2 safe windows and entire paths

**PROVED**: `coulomb-repulsive/lean/RepulsiveChaos/Infra/Flow/Good.lean`. Exact statements of `safeWindow_agreement`, `safeWindow_aeeventually`, `goodInitial_characterize`, `particleFlow_eventually`. Target build passed (6574 jobs); independent imported-file audit for these four declarations: `[propext, Classical.choice, Quot.sound]` each. 

The closed interval uniqueness argument uses Part A's interior uniqueness then continuity at both endpoints (m=0 handled separately). Strict separation makes the continued and singular particle fields exactly equal. Measurability of the safe windows is the complement of a countable union of bounded collision tubes; their summable geometric bounds imply the almost-everywhere safe tail on each window, after countable spatial exhaustion. Every entire collision-free path has a positive pairwise minimum over each compact window, hence eventually solves the regular ODE there. Conversely, patch compatible windows via an integer horizon ceil |t|+1, using the finer of two good cutoffs on their common window; locally the patched path is an ordinary regularized trajectory with the singular field. This proves exact characterization, conullness, unique entire path and eventual **equality**, not just convergence, uniformly over each fixed time window a.e. No new sorry, nonstandard axioms or changed statements. Next: F3 joint Borel, volume and density in Density.lean.



## 2026-12-23 — Part D F2 collision tube, resumed after reassignment

**PROVED**: `coulomb-repulsive/lean/RepulsiveChaos/Infra/Flow/Tube.lean` with exact `collisionTube` and `collisionTube_bound`. This is the previously saved checked proof, now rechecked after the chief explicitly unfroze F1–F3. Target build succeeded (6570 jobs); both declarations have only `propext, Classical.choice, Quot.sound`. The pair tube is closed and its volume is O(η³), using the position coordinate volume and finite bounds on all other coordinates; the regularized flow preserves volume and relative distances move at bounded speed. A mesh of O(η⁻¹) points gives O(η²) on the finite window, constants independent of η. Empty and one-particle systems covered. No sorry or nonstandard axioms. Next: Good (safeWindow agreement, Borel-Cantelli and exact good-set characterization).



## 2026-12-23 — W1 E7 handoff (main 56c6bae)

**PROVED** before receipt of the new E7 ownership order: `Forward/PartW1.lean`, `survLaw_probability_repulsion` and `forward_equality_repulsion`, exact blueprint equality. Target build passed (7138 jobs), imported-file audit standard axioms only for both. Use repulsion_no_explosion on each collision-free initial condition, lift to a full product-a.e. survival event using the measurable superset of the null-measurable survival set, and apply equal finite masses to the forward domination. The file is under the chief-requested name PartW1; Team A can choose its version. No work on contraction or forward_part was started other than read-only planning. E7 relinquished; resuming Part D Infra/Flow, starting with the previously verified Tube node.



## 2026-12-23 — dot W1: signed flux, pair Dynkin, and E1 (merged main b2d54d2)

**PROVED**: `Stops/OriginalPair.lean`. `OriginalParams.stop_flux : FluxBound ...` and `original_dynkin`, `OriginalParams.stop_dynkin : DynkinPair ...` use precisely the given statements and the very same original stop of T4. `OriginalParams.isGoodStop` and `stop_exists_of (htot : ExitTotalStatement I) (_hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) : StopExistsStatement I α Mα Λ` close E1 conditional only on the stated exit input (the angular input is redundant with that input). Target build passed (7242 jobs); independent imported-file audit:

```
'VPFPChaos.Stops.OriginalParams.stop_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.original_dynkin' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.OriginalParams.stop_dynkin' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.OriginalParams.isGoodStop' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.stop_exists_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Flux: differentiate the phase-shift invariant test to get invariant velocity gradients. For every external particle append its distinct label to the tagged pair, transport the signed test (separate positive/negative parts) to the three-particle marked law via T4 and exchangeability, and sum exactly N−2 equal integrals. The bounded compact good density gives the Jreg pairing by Fubini; its RN flux equals Jflux a.e. and vanishes off Aset. Weighted Hölder and hJ bound the **absolute value of the signed integrated flux**, not an unsigned average. Since LpW is the 256th power, raise CF to max(old CF, 2 (CA C0³)^(1/256)), preserving all other constants. Pass to the full original law using dominated convergence of signed integrals on the increasing originalBox sets; separation and bounded C³ test give an integrable bound at fixed N.

Dynkin: apply the surviving Dynkin inequality with zero killing directly to the original stopped regular process, split its generator into the internal generator plus exactly fluxTerm, and drop the nonnegative terminal observable. Truncate arbitrary nonnegative measurable φ by min(φ,n), integrate the real inequality, and take monotone convergence on the left, dominating truncated positive parts by the untruncated ones. Permutation covariance of canonical paths and sample law transports the prefix result to every injective pair. Holds for every horizon T' (even beyond T), as required. E1 shrinks to min(T,1). No sorry, nonstandard axioms or heartbeat overrides. Section 3 assignment complete; moving to the already assigned E7 forward group. Part D still frozen.



## 2026-12-23 — dot W1: original stop, T4 (merged main bd3d104)

**PROVED**: `Stops/Original.lean`, `StopExtras` and exact blueprint
`stop_in_original_variables (htot : ExitTotalStatement I) ...`.
Target build passed (7212 jobs); independent imported-file audit:

```
'VPFPChaos.Stops.stop_in_original_variables' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.original_params_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.OriginalParams.stop_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.OriginalParams.stop_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.original_marked_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Canonical regular process independent of truncation and law; stop is the marked stop with B=0 and a discard on nonzero initial noise. A positive stop has strict kernel separation through the endpoint (radius half the Good threshold); hence it is strictly below the lifetime when finite and positive, and the stopped singular path is adapted everywhere. Relabelling is pathwise. Augment the restricted original initial law by independent uniform marks, project to each sample space via measure-preserving maps; the two stops coincide a.e. by Galilean invariance, and the clock integration yields the exact weighted marked integral. Restrict the original law by position balls and pass to the union via monotone measure and integral convergence, without requiring any torus special-case support. For small N use the zero stop and enlarge C by a finite sum of reciprocal failure rates, not the erroneous uniform reciprocal at N=3. 

For T5, use `OriginalParams`, `original_params_exists`, `OriginalParams.data`, `OriginalParams.stop`, `stop_big`, `stop_small`, all structural/probability/dual lemmas and the marked/base measure transfer. The data family shares the same stop at every truncation and carries hJ intact; signed flux requires a dominated-convergence step rather than monotone convergence of signed integrals. `CF` provisionally chosen as 2 CA C0³ in the internal parameter bundle; it can be enlarged in E1 if necessary without altering the stop. No sorry or nonstandard axioms. Next: OriginalPair/T5 and stop_exists_of as ordered at bd3d104, then forward E7.


## 2026-12-23 — dot W1: total exit assembly (merged main 2a4b2e4)

**PROVED**: `Stops/Total.lean`, `exit_total_of (hV : ExitVStatement I) (hQ : ExitQStatement I) (hM : ExitMStatement I) (hR : ExitRAttractiveStatement I) : ExitTotalStatement I`. The V, Q, M interfaces reproduce their blueprint statements, as authorized, since the actual files are not yet on main. Target build passed (7000 jobs); imported-file audit:

```
'VPFPChaos.Stops.exit_total_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Preserves all quantifier dependencies: initial-discard threshold chosen first, then max A0m A1 and M1 after l0,C0, then M, CA, T0,Cs0 before the six estimate constants and the maximum threshold N0. For attraction, log N ≤ N^(1/5) eventually by a checked little-o limit; for repulsion the comparison is immediate. Signs of supplied constants need not be assumed positive: each coefficient is increased to its nonnegative part before multiplying the rate. The six weighted masses from exit_decomposition then add with one common failureRate. No sorry, nonstandard axioms, or heartbeat override. Remaining dependencies precisely the four stated hypotheses; assembler itself closed. Next: Original.lean.


## 2026-12-23 — dot W1: repulsive first-distance exit (merged main 2a4b2e4)

**PROVED**: `VPFPChaos/Stops/ExitRepulsive.lean`, `exit_R_repulsive` with the exact blueprint statement and no added hypotheses. Canonical build passed (6938 jobs); independent imported-file audit:

```
'VPFPChaos.Stops.exit_R_repulsive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Alternative proof to the occupation-time sketch: use a preceding fine mesh of width N⁻⁵; for N sufficiently large the pre-exit speed control `rd_move` ensures that a pair hitting r* is within 2r* at the preceding mesh point. The stop cannot be zero because the initial discard excludes distances ≤D², and r*<D² for large N. The mesh time is strictly before ζ₁, so the weighted exit integrand is bounded by the corresponding mesh survivor integrand using monotonicity of Aint. The exact positive Coulomb pole, uniform on the torus via the nearest period representative, gives H₂≥Σ|v|²+c(log N)²/2 whenever the pair is in this small sphere and the configuration is in Aset. Since λ≥λ₀/2 the dual weight retains exp(−λ₀c(log N)²/1020), hence after Hölder the gain exp(−λ₀c(log N)²/1024)≤N⁻⁸ for sufficiently large N. A crude radial integral cut off at 1 suffices, with a finite constant independent of N. The N² pairs and O(T₀N⁵) mesh points yield even C N⁻¹≤C N⁻¹/⁵. No hidden exponent loss, no need for angular lemma or occupation estimates. No sorry, forbidden axioms or heartbeat override.

Part D: the collision-tube estimate was independently built with standard axioms, but retained unpublished locally when Team A's new orders at 9985319 requested prioritizing Part C and freezing Infra/Flow at Core/Regular. Next: Total.lean.


## 2026-12-23 — dot W1: Part D F1 regularized flow (this commit; merged main 3630135)

**PROVED**: `RepulsiveChaos/Infra/Flow/Regular.lean` in Part D: exact definitions `IsRegularTrajectory`, `regularFlow`, exact statements `regular_trajectory_exists_unique`, `regularFlow_facts`. Also reusable `regular_particleField_lip` and `regularFlow_trajectory`. Canonical target build passed (6496 jobs), independent signature/axiom audit:

```
'RepulsiveChaos.IsRegularTrajectory' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regularFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regular_trajectory_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regularFlow_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regular_particleField_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.regularFlow_trajectory' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Use the generic global ODE existence and two-sided Gronwall uniqueness in Part A. The particle field is (1+2L)-Lipschitz for any L-Lipschitz kernel, from the sup norm on configurations and the normalized finite sums; the empty system needs no nonzero-N hypothesis. The chosen regularFlow satisfies the global ODE, hence group by autonomous time translation and uniqueness, and joint continuity by continuous dependence. Conjugate by the product permutation splitting position and velocity coordinates, apply the Part A generic Liouville theorem for Lipschitz Hamiltonian-type fields, and conjugate back; does not assume a Part A cutoff or differentiability at the radii. The force bound and coordinate mean-value inequality on the interval between 0 and t give the stated speed and displacement inequalities for both signs of t. No theorem statement changes, sorry, nonstandard axioms, forbidden declarations or heartbeat overrides. Team A should replace the duplicate skeleton definitions and declarations by importing Core and Regular at merge. Next: Tube.lean.


## 2026-12-23 — dot W1: Part D F1 core force (this commit; merged main 3630135)

**PROVED**: `coulomb-repulsive/lean/RepulsiveChaos/Infra/Flow/Core.lean`: `coreForce_bound`, `coreForce_secant`, `continuedForce_bound`, `core_inner_derivative`, `core_outer_derivative`, `coreForce_odd`, exact D2a statements. Target build passed (6408 jobs). Independent imported-file audit:
```
'RepulsiveChaos.coreForce_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.coreForce_secant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.continuedForce_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.core_inner_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.core_outer_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepulsiveChaos.coreForce_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Rather than decomposing line segments into sphere crossings, factor the continued force as the bounded radial unit map x/max(ε,‖x‖) times the scalar ε⁻² (min(ε,max(η,‖x‖))/ε)^(−σ) (max(ε,‖x‖)/ε)^(−2). The radial unit map is 2/ε-Lipschitz and norm ≤1, scalar powers are Lipschitz on positive half-lines by the one-dimensional derivative bound, and the bounded product is globally Lipschitz. Factorization is verified in all three radial branches; the uniform ε⁻² norm bound follows separately, including x=0, using the inner exact norm ε⁻²(‖x‖/ε)^(1−σ). This also yields continuity of the true force at zero, while each point away from zero has a neighborhood where the continued force agrees. For the derivatives use the squared-norm chain rule, valid for every real power away from zero, and the scalar-times-vector derivative. No statement differences, no sorry or nonstandard axioms in the new file. In keeping with the ownership rule I did not edit the skeleton `Infra/Flow.lean`; Team A can replace its six declarations by importing `Infra.Flow.Core` at merge. REPORT-W1 stays here (the Part D reports file belongs to the planner). Next `Regular.lean`.


## 2026-12-23 — dot W1: stopping time and lifetime (this commit; merged main 5b8e1a4)

**PROVED**: `Stops/Lifetime.lean`, all T2/T3 declarations: `zetaFull`, `totalExit_eq`, `z1_le_lifetime`, `lifetime_theta`. No mathematical statement change: N arguments explicit for the existing hierarchy Aint and zeta1 definitions, and blueprint Hier.theta is the library's thetaInit. Target build passed (6924 jobs), signatures and transitive axioms:

```
'VPFPChaos.Stops.zetaFull' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.totalExit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.z1_le_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.lifetime_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The full clock uses the closed superlevel of the continuous nondecreasing primitive. Its finite first hit is attained; the strict survivor at T is exactly A_T<e, including the T=0 endpoint and any real clock mark. Instead of normalizing the finite mark measure, directly permute the product measure and apply Tonelli to the survivor event: each clock fibre has Exp(1) mass exp(−A_T) when T<ζ₁ and zero otherwise. E_eq_mu identifies total survivor mass, and subtraction from the finite mass ν(univ) gives totalExit exactly, without assuming ν nonzero. For ζ₁≤lifetime, compare the regularized path on every strictly pre-stop compact time interval using the positive radius rStarE/2 and regProcess_eq_solOf. If the finite lifetime were strictly earlier than ζ₁, this yields strict inequality at the lifetime itself, a contradiction. N=1 necessarily has ζ₁=0 by the strict speed cutoff (log 1=0). The frame identity is deterministic: shift any admissible particle solution by common position A+tB and velocity B, preserve all singular differences and the genuine integrals, and apply the inverse shift; torus thetaInit is identity. Hence the sets of admissible horizons, and their suprema, coincide for every noise, not just a.e.

No sorry, admit, forbidden declarations or heartbeat override. All three assigned STOPS files complete: seven mesh lemmas, two repulsion theorems and four lifetime declarations. Proceeding to Part D Infra/Flow under the explicit scope extension.


## 2026-12-23 — dot W1: repulsive non-explosion (this commit; merged main b2aa66a)

**PROVED**: `Stops/Repulsion.lean`: both E1 `energy_exit_prob` and E2 `repulsion_no_explosion : RepulsionNoExplosionPart`, exactly as given in the STOPS blueprint. Both standard-axiom-only, direct Lean check with both autoImplicit flags false passed, canonical target build passed (7086 jobs), then imported-file axiom and signature audit:

```
'VPFPChaos.Stops.energy_exit_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.repulsion_no_explosion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Proof: shift the energy h=H_N+C_gN+1 so that each shifted pair term is nonnegative, using the exact ordered-pair count. Use the repulsive Coulomb pole uniformly near the period set (nearest lattice representative on the torus) to separate its finite sublevels. Rather than mollifying min(h,E) as in the blueprint sketch, use a positive-sublevel test ψ=χ(E−h), localized by a smooth compactly supported cutoff χ=1 on the separated bounded configurations reachable before the stop up to T. On the live set ψ>0 implies h<E, hence speed ≤√E and separation; integration of the position equation bounds the reachable spatial region, so χ is identically one in a neighborhood of each pre-stop configuration up to T. Thus genK ψ=−6σN there, via the exact kinetic/potential drift cancellation and the velocity Laplacian. The first hit of ψ≤0 is a stopping time and attains the closed set. The stopped Dynkin formula with zero rate gives E−E[ψ(Z_{T∧τ})] ≤ h(z0)+6σNT; since ψ≤E globally and ψ≤0 at a hit, the stated probability estimate follows. If h(z0)≥E the bound follows directly from the total mass 1. Compact support gives IsC3b, without requiring a global derivative bound for a potential on the lifted torus. The elementary squared-norm Laplacian was proved privately, following the existing occupation proof, to avoid a dependency on that separate group. No assumptions or statement changes. For E2, pass E=m+1→∞ and intersect over integer horizons, transferring the a.e. event from the Dirac-marked product to the noise law. N=0 (which the secondary statement permits) has an explicit constant empty configuration. 

No sorry, admit, nonstandard axioms, forbidden declarations, or heartbeat override; no out-of-scope edits. Next: Lifetime.lean (T2/T3).


## 2026-12-23 — dot W1: Section 3 mesh group M (this commit; merged main aa9ba67)

**PROVED**: `Stops/Mesh.lean`: all seven blueprint declarations `Qf_move`, `ordered_sum_lower`, `rd_move`, `exitQ_mesh`, `exitM_mesh`, `noise_event`, `exitV_mesh`. The statements match the blueprint with the existing explicit-N definitions. Standard axioms only, no sorry, no changes outside the file and this report. The target `lake build VPFPChaos.Stops.Mesh` passed (6922 jobs); the following independent audit checked all seven signatures and their transitive axioms.


```
'VPFPChaos.Stops.Qf_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.ordered_sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.rd_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.exitQ_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.exitM_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.noise_event' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Stops.exitV_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The preceding mesh construction uses ceil(t/δ)-1, hence always a strictly earlier point for positive stops, also at exact grid times. The deterministic distance bound integrates the relative velocities (the common mark cancels); the endpoint is a Lebesgue-null singleton. The ordered-prefix combinatorial estimate uses induction with the prefix extended by the first chosen label. The Brownian event uses a finite union and the exponential tail, absorbing the horizon into N0. For the repulsive radius rStarE = (N L²)⁻¹, the blueprint prose bound C(NL)² must be C N²L⁴, still o(1) drift impulse on meshes N⁻³; this is explicitly proved using log⁴ N = o(N). The attractive bound is included in that bound. No theorem statement changes. Qf_move actually admits N0=1. Next: Repulsion.lean, then Lifetime.lean.



## 2026-12-23 — dot W1: final forward domination (this commit; merged main 4b748bd)

**PROVED:** `Forward/Dominate.lean`: F9 `forward_test_inequality`, F10 `measure_le_of_forall_test`, F11 `forward_dominate_from_parts`, and ENDGAME E7 `forward_dominate`. Each exact blueprint statement, no extra hypotheses. The intermediate proofs are all closed. **Part C forward group complete.**

Proof architecture and checks:
- The cutoff is a Lipschitz periodic distance-to-safe-set cutoff (this is sufficient for the existing semigroup and convolution theorems). Compact supports of the forward tests lie in some uniform exhaustion stage. The spatial convolution is globally smooth, its derivative is jointly continuous, and its local bounds follow from positivity and mass one. We use the smaller mollifier scale ε≤1/(32n) to obtain the strict separation margin 3/(16n)>ρ=1/(8n); outside the regularisation region the test vanishes locally so both generators vanish, including their second-order terms. The kernel-checked chain rule gives the nonnegative velocity square contribution. The time-dependent weak identity yields the lower comparison with loss Cεt, and uniform Lipschitz-convolution error removes ε without requiring differentiability of the semigroup flow.
- For each safe exhaustion stage, the killing factor equals one on the entire safe path event, and the nonnegative killed semigroup dominates that event payoff. The cutoff error 3δ disappears, then dominated convergence over the exhaustion gives the true surviving law. On Wiener paths starting at zero (a.e.), the safe regularised events are equivalent to the corresponding true separated trajectories. The actual survival event is null-measurable and the stopped evaluation is a.e.-measurable under its restricted law, so the mapped measure and its integrals are genuine, not a junk value. Cell wrapping preserves collision freedom and periodic test values. The t=0 endpoint uses the initial law directly.
- For F10, saturate a compact subset of the carried collision-free domain by periods, and prove its saturation is closed by projection of a closed relation with compact fibre. Its intersection with the fundamental cell is precisely the original compact set, including half-open boundary faces. Smooth periodic cutoffs of the saturation via mollification are bounded in [0,1], eventually equal its indicator pointwise, and have uniformly safe compact support modulo periods. Dominated convergence for the two finite carried measures and inner regularity of the first measure on measurable subsets give domination on the restricted collision-free domain. The argument only needs eventual pointwise equality, not monotonicity of cutoff functions.

The proof follows the blueprint's strategy, with the internal stricter mollification reserve and bounded approximants just described; none alters the theorem statements. Direct Lean check passed with -DautoImplicit=false and -DrelaxedAutoImplicit=false. Canonical target `lake build VPFPChaos.Forward.Dominate` passed (6956 jobs) after the survivor definitions were separated as ordered. All new code in owned files; no sorry, admit, axioms, forbidden declarations, or heartbeat overrides. No Mathlib/pin changes. Team A should add imports `Forward.SurvDefs` and `Forward.Dominate` to its root, and reuse the canonical survival definitions.

```
'VPFPChaos.forward_test_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.measure_le_of_forall_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.forward_dominate_from_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.forward_dominate' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.survLaw_carried' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.survLaw_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.forward_mollified_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.forward_killed_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.forwardTest_approx_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.safeEvent_payoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.solAt_aemeasurable_surviving' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The current user assignment was explicitly confined to Part C Forward and this report. The subsequent proposed Part D order is recorded, but no modification to Part D has been made within this assignment.

## 2026-12-23 — dot W1: survival-law definitions (this commit; merged main 4b748bd)

**PROVED:** `Forward/SurvDefs.lean` contains `wrapConfig` and `survLaw` exactly as specified in E7 of the Endgame blueprint, separated at the chief's request. It imports the canonical `solAt` from `SmallOff.lean`. Both definitions compile (target build 6852 jobs).

```
'VPFPChaos.survLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.wrapConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No differences from given definitions. The measurable-event, measurable-map and carrier lemmas, and F9–F11, are checked in the following `Dominate.lean` assembly.

## 2026-12-23 — dot W1: weak backward equation (this commit; merged main 93bc619)

**PROVED:** `Forward/PkWeak.lean`, `Pk_weak` (F4), exact statement of the blueprint, including arbitrary signed bounded measurable periodic η. No additional hypotheses. First prove that the smooth periodic tests with compact velocity support have bounded derivatives through order three and bounded generator; use the velocity reflection identity `genAdj_eq_genReg_flip`. A regularised process is a stopped system at the first velocity-bound hit, without any separation requirement: the separation hypothesis in Glue.O4 is unused, so the local variant `stoppedSys_of_regProcess_no_sep` retains its proof verbatim except for removing that hypothesis. `isRegProcess_regSol` exposes the explicit witness from O1; `killRate_state` gives the adapted clock for arbitrary nonnegative bounded measurable state killing. Remove the velocity stop by dominated convergence: each continuous path is eventually live through the entire fixed interval, and compact velocity support bounds the generator independently of the stop level. Duality identifies pairings with expectations under the finite initial law `ψ dy|domain` and Wiener noise, then Fubini gives the weak identity. Finally shift η by a bound B, apply the nonnegative rate result, and remove the shift with the integrating factor exp(j B r); the scalar primitive is absolutely continuous, so this step handles merely measurable η.

Direct Lean check passed (autoImplicit=false, relaxedAutoImplicit=false); canonical `lake build VPFPChaos.Forward.PkWeak` passed (6922 jobs). No sorry, forbidden declarations, heartbeat override, or edits outside owned files. Axiom checks:
```
'VPFPChaos.Pk_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk_weak_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.regProcess_killed' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.genAdj_eq_genReg_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.genReg_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Dynkin.isRegProcess_regSol' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Dynkin.stoppedSys_of_regProcess_no_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Dynkin.killRate_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk_pair_eq_expectation' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk_integrable_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**OPEN:** F9–F11, final assembly in `Dominate.lean`. The exact `survLaw` and `wrapConfig` definitions are in the Endgame blueprint, not yet present in main's library. I will use the exact blueprint definitions in Forward's assembly if they have not appeared by then; please import them rather than duplicate. The proof will account for the a.e. zero-start property of Wiener paths and the measurable survival-event/path-map construction.


## 2026-12-23 — dot W1: killed semigroup duality (this commit; merged main a7fe396)

**PROVED:** `Forward/Duality.lean`, `duality` (F3), with the chief's explicitly approved periodicity hypothesis `hηp : IsPeriodicConfig I.geom N η` and otherwise unchanged statement. No positivity assumptions on η, ψ, χ, or j. The pathwise identity uses `Phi_reverse`, reversal of the primitive of the killing rate, and `Phi_cell_invariant`; Fubini is justified by joint measurability and integrability. The bound for the exponential factor is `exp (|j|*Bη*r)`. On the cell, composition of a bounded velocity-supported integrable test with the flow is integrable: in whole space by volume preservation, on the torus by the bounded initial position and a velocity bound from the regularised path equation. `wiener_rev` transfers the noise integral to the original Wiener law. The new public measurability and integrability helpers are intended for `Pk_weak` and final assembly.

Direct Lean check passed; canonical target build passed (6906 jobs).
```
'VPFPChaos.duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Phi_cell_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Phi_measurable_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Phi_cost_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk_weight_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No sorry, or heartbeat override.

**OPEN:** `Pk_weak`. Note that the blueprint permits signed bounded η and the existing `KillRate` requires nonnegative killing. Plan to prove the nonnegative case using the stopped Dynkin theorem and then shift η by a constant and recover the signed case by the integrating factor. No additional sign assumption on the final theorem.

## 2026-12-23 — dot W1: killing outside the safe region (this commit; base main e23cc1d)

**PROVED:** `Forward/SmallOff.lean`, `Pk_small_off` (F7) and `Phi_eq_solAt` (F8), exact blueprint statements; public `solAt_eq_solOf` consistency helper. `solAt` was not in the library, so it is defined exactly as prescribed in the STOPS blueprint, with the initial configuration as the junk value after the lifetime. **Coordination:** Team A can import this definition from `Forward/SmallOff.lean` instead of duplicating it in Stops.

For F7, the probability of uniformly small noise on a sufficiently short positive interval is obtained by continuity of each of the finitely many paths and continuity from above of the complement measures. No quantitative Brownian estimate is needed for this qualitative existence of the killing constant; all blueprint assumptions retained. The deterministic short-time estimate uses a uniform regularised force bound and velocity increments; an entry into U would imply bounded initial/intermediate velocities, small displacement, and membership of the initial configuration in V, a contradiction. The integrable majorant is `B*(1_{Eᶜ}+exp(-j*τ))`. For F8 both directions use separation, the existing lifetime and regularised-solution lemmas, and uniqueness on restricted time intervals.

Direct Lean check passed; canonical target build passed (6850 jobs).
```
'VPFPChaos.Pk_small_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Phi_eq_solAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.solAt_eq_solOf' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No statement changes, sorry, or heartbeat overrides.

**OPEN:** item 8, starting `duality` with the agreed periodicity of η.

## 2026-12-23 — dot W1: torus unfolding and periodic equivariance (this commit; merged main bf5a1ce)

**PROVED:** `Forward/Unfold.lean`, `Phi_cell_invariant` (F2c), exact blueprint statement; auxiliary `Phi_lattice_equivariant`, `Phi_periodic_update`, `Pk_periodic`. The proof compares fundamental domains rather than expanding a finite lattice sum: periodic equivariance of the lifted flow follows by uniqueness of the shifted regular ODE; the pullback of the configuration cell is another fundamental domain. Mathlib's `IsAddFundamentalDomain.setIntegral_eq` equates the periodic integrals, and volume preservation and the indicator integral-map identity give the desired result. The original support/boundedness/integrability inputs are retained; the fundamental-domain equality is more general (integrability is equivalent on the two domains). In whole space the cell is univ. The semigroup periodicity lemma explicitly requires periodic killing rate and input.

Direct Lean check passed; canonical target build passed (6750 jobs).
```
'VPFPChaos.Phi_cell_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Phi_lattice_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Phi_periodic_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No statement changes, sorry, or heartbeat overrides.

**OPEN:** `Pk_small_off`, `Phi_eq_solAt` (item 7).

## 2026-12-23 — dot W1: volume preservation and path reversal (this commit; merged main 5151729)

**PROVED:** `VPFPChaos/Forward/Liouville.lean`, `Phi_measurePreserving` and `Phi_reverse` (F2a/b). Both statements unchanged, no new assumptions. For volume preservation, subtract the primitive of the velocity noise increment from the position slot of the split deterministic ODE. The resulting Hamiltonian flow has the time-dependent force evaluated at translated positions. Global Lipschitz continuity and the existing Part A Lie–Trotter Liouville theorem apply; conjugation by the split equivalence and translation preserve volume. For reversal, the reversed noise increment is exactly the difference between the forward increments at the terminal and reversed times. Reverse the shifted ODE on the closed interval; the initial state is the flipped terminal state and Gronwall gives equality on the interval. No requirement that the initial noise value be zero. No differentiating the flow, sorry, or heartbeat override.

Direct Lean check passed; canonical target build passed (6716 jobs); targeted Part A dependency build passed (5842 jobs), with no edits to Part A.
```
'VPFPChaos.Phi_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Phi_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**OPEN:** `Phi_cell_invariant` (Unfold.lean), with periodic equivariance.

## 2026-12-23 — dot W1: killed semigroup and convex cutoff (this commit)

**PROVED:** `VPFPChaos/Forward/Semigroup.lean`, `Pk_props` (F1), `exists_cutoff` (F6); exact blueprint statements, no new hypotheses. Public helper `Pk_integrand_continuous_noise` establishes continuity in the noise for continuous input and killing rate, useful in duality. The uniform spatial Lipschitz constant is `(Lψ + B*j*Lη*t) * exp((1+L)*t)`. Joint continuity uses a clamped regularised path on a compact time interval, its continuous parametric primitive, then dominated convergence on the product Wiener probability. The cutoff is the primitive of `smoothTransition ((y-δ)/δ)`, so `φ'∈[0,1]`, `φ''≥0`, `φ=0` on `y≤δ` and `y-2δ≤φ(y)≤y` for nonnegative arguments. No statement modification, approximation of the flow derivative, sorry, or heartbeat override.

`Pk_props` as stated does not assert periodicity, so does not need periodicity hypotheses. The separate periodicity lemma will use periodic input and killing rate with flow equivariance in the unfolding/duality steps.

Direct Lean check passed without diagnostics; canonical target build passed (6832 jobs).
```
'VPFPChaos.Pk_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk_integrand_continuous_noise' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**OPEN:** next `Phi_measurePreserving`, `Phi_reverse` (item 6).

## 2026-12-23 — dot W1: mollify the backward equation (this commit; base main d8972f1)

**PROVED:** `VPFPChaos/Forward/Mollify.lean`, `VPFPChaos.mollify_backward` (F5).
The blueprint statement and all hypotheses are unchanged. The proof works for
every smooth nonnegative supported probability mollifier, not just a chosen
scaled bump. The explicit constant is `3 * N * Lu * (1 + Lf)`, independent of
the time horizon, killing rate, kernel derivative norms, and mollifier radius.
The unused blueprint inputs are retained. No new hypotheses, sorry, or heartbeat
override.

The proof uses the entire integer lattice in the position slots, locally finite
periodised tests (including their derivatives), the fundamental-domain identity
for the restricted measure, and compact-support integrability in the lifted
space. The directional estimate transfers the difference quotient to the
Lipschitz input because the multiplier is invariant in the corresponding
direction. No weak differentiability of U or force is used. FTC on the closed
time interval gives the derivative and we extend the error by zero outside
that interval. Both spatial geometries and the t=0 case are included.
The helper infrastructure is longer than the blueprint's estimate because
the periodisation, differentiation and unfolding are all proved explicitly.

Direct Lean check succeeded; canonical target build passed (6734 jobs).
```
'VPFPChaos.mollify_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.mollify_directional_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.forceReg_periodic_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.mollifyConv_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.mollifyConv_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**OPEN:** next `Pk_props`, `exists_cutoff` (item 5). The periodicity helper
`forceReg_periodic_update` is available for the flow/semigroup proofs.

## 2026-12-23 — dot W1: time-dependent weak formulation (this commit; base main 51b4150)

**PROVED:** `VPFPChaos/Forward/WeakTime.lean`, `VPFPChaos.weak_timedep`.
The blueprint statement is unchanged, including its uniform spatial support
and collision separation hypotheses. No additional assumptions, no sorry,
no heartbeat override. Verify spatial periodicity of the generator and its
vanishing near collisions; use uniform compact-domain continuity and clipped
periodic tests to deduce joint continuity of the integrals against the
narrowly continuous probability. Differentiate directly: a uniform Taylor
remainder from the time derivative controls the moving-test term in little-o
form; the frozen-test term follows from the given weak equation. FTC gives the
same identity as the blueprint mesh proof. The degenerate T=0 case is explicit.

Direct Lean check succeeded; canonical build passed (6710 jobs).
```
'VPFPChaos.weak_timedep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Team A has checked and merged Wiener reversal (4f7f4d8). The whole-library
setup build had progressed to 7077/7125 when the cloud execution session
disconnected; this is not a source failure. Targeted dependencies and the
assigned file were separately built and verified. Resume the full setup
after the next independent proof batch.

**OPEN:** next `mollify_backward` (item 4).

## 2026-12-23 — dot W1: Wiener reversal (this commit; base main d28d6b6)

**PROVED:** `VPFPChaos/Forward/WienerRev.lean`, `VPFPChaos.wiener_rev`.
The given statement is unchanged. Prove that each reversed scalar process
is Gaussian by finite linear combinations and compute covariance using
`min(max r s,max r t)=max r s` and truncated subtraction. Equality of
finite-dimensional distributions, independence across coordinates and
the fact that the coordinate evaluations generate the path Borel
sigma algebra give invariance of the one-particle measure. The finite
product map gives the stated N-particle result, including N=0. All
maps are measurable; no stochastic integral or new axioms.
Direct Lean check and canonical build succeeded (6688 jobs).

```
'VPFPChaos.wiener_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Team A accepted F0 and confirmed the F3 correction in d28d6b6.
The additional periodicity audit: `Pk_props` asserts no periodicity
conclusion, so no hypothesis needed for its stated bounds/continuity;
a separate periodicity lemma will require periodic η and ψ for assembly.
`mollify_backward` already assumes periodic η and every U_r, hence ψ
by the identity at zero. `Pk_small_off` uses only pointwise support
and killing bounds in periodic exhaustion sets, so requires no
periodicity of η or ψ. Recommendation: keep these three given statements;
add the periodicity auxiliary lemma at the semigroup step.

**OPEN:** next `weak_timedep` (item 3).

## 2026-12-23 — dot W1: forward definitions (this commit; base main 5ee725f)

**PROVED (definitions):** `VPFPChaos/Forward/Defs.lean`: `Phi`, `flipV`,
`revNoise`, `Pk`, `genReg`, `genAdj`, `Kcl`, `Kop`.
F0 exactly, using the existing `VPFPChaos.Dynkin.genK`, `regSol` and
`forceReg`; no duplicate library definitions or scratch imports.
The public namespace is `VPFPChaos`, not `Blueprint`. No change to the
mathematical definitions or to the given statements.

Lean/Mathlib v4.37.0, direct check and build succeeded (6684 jobs, no
Mathlib rebuild). `#print axioms` for all eight:

```
'VPFPChaos.Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.flipV' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.revNoise' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Pk' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.genReg' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.genAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Kcl' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPFPChaos.Kop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**OPEN:** item 2 `wiener_rev` is next; remaining F1–F11 not yet verified.

**STATEMENT_ISSUE (F3 / future item 8, `duality`):** the statement lacks
periodicity of the killing function `η` in the torus case. This is not
just a missing proof input. For N=1 (zero force), r=1, choose
`η(x,v)=1_{x_1≥1}` on the lifted configuration, `χ=1` and `ψ` the
indicator of a velocity box of volume one with first component in
[H,H+1]. Both test functions are periodic and meet the stated bounds.
Choose M so that the probability of `sup_{s≤1}|c w(s)|≤M` exceeds 3/4.
For each fixed noise, change the left initial velocity to the final
velocity u (a translation); on that event the lifted forward position
satisfies `X_s^1 ≥ s(H-2M)` for x in the unit cell. If H>2M+2, for at
least half the time the killing equals one. The left side is at most
1/4 + exp(-j/2). On the right the reversed path starts at position in
the cell and velocity -u; on the same bounded-noise event its first
position never exceeds 1, so the right side is at least 3/4. For large
j these contradict the stated identity. Recommendation: add
`hηp : IsPeriodicConfig I.geom N η` to the blueprint F3 statement
(as already required by F4). The paper's killing is periodic, so this
does not alter its intended argument. No given statement edited;
continue independent items.
