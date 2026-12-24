# dot P report — Part E

## 2026-12-23 — Gate E2a

GATE E2a READY

D2b submitted on dot/p at 34249a750b831552c5177c59f1630927f630e6f4. E2a prepared under approved E1 and D2a order corrections; current E2a SHA is the enclosing commit. No main merge requested.

* ThermalChaos package, Lean 4.37.0 and the pinned Mathlib/Part A path dependency. Six modules implement S1–S4, K1–K3, F1–F3, P1–P5 and the paper attraction/repulsion/trajectory statements. Actual position domain is the canonical half-open cell in torus geometry; proof of wrap membership checked, all law/distance and cemetery interfaces explicit. Equilibrium uses a.e. bounded probability density and Gibbs equation only; positive finite normalizer proved separately. Headline constants before choices of ρ and N; KL in ENNReal, half-TV explicit. No assumed particle or reference flow.
* Four proof blueprints: GEOMETRY-GREEN.md (K1, Newton split and PSD K3), SETTING.md (S2/S3/headlines), FLOW.md (maximal positive lifetime, canonical-volume patches, transported sublaw), ONE-SIDED.md (scalar/tensorised entropy, proxy, exact partition). Complete on-paper routes for E01/E04/E06/E07; exact statement, proof size, witness and constant order per declaration. The generic W2 periodic Green construction is not yet on main (W2 still completing OccStar); do not duplicate it or assume it. Reuse when W2 checked and merged, with provenance. Part C local-flow files are stochastic and use different geometry; exact adaptations of the checked generic patch/continuation arguments specified, no Part C dependency.
* Verification: lake build ThermalChaos passed (6505 jobs). 135 named declarations checked with #print axioms: 40 OPEN theorem proofs explicitly sorryAx; wrapVec_mem_cell PROVED with only standard axioms, no sorryAx in any definition or checked theorem. AXIOMS-E2a.txt contains exact output. NAMES-E2a.txt and lean/Names.lean contain checked signatures. Integral scanner thermal prefix: 204 scanned, 0 suspicious. Smooth means (⊤ : ℕ∞), not analytic.
* No changes outside thermal-no-cutoff/lean, and no edits to ORDERS.md. No later E nodes attempted. Request approval and allocation; rest of Part E waits while chief reviews.

### Declaration inventory (full axiom output in AXIOMS-E2a.txt)
* Infra/Flow.lean: local_particle_flow (OPEN), lifetime_facts (OPEN), finite_lifetime_close (OPEN), flow_measurable (OPEN), flow_volume (OPEN), laws_probability (OPEN), B_correction (OPEN), flow_likelihood (OPEN), sublaw_density (OPEN), path_events_measurable (OPEN).
* Infra/Green.lean: geometry_facts (OPEN), torusGreen_exists_unique (OPEN), torusGreen_facts (OPEN), torusGreen_poisson_off (OPEN), green_bounds (OPEN), mollifier_facts (OPEN), green_split (OPEN), smooth_positive_form (OPEN), smooth_B_lower (OPEN).
* Infra/OneSided.lean: psi_facts (OPEN), centered_facts (OPEN), restricted_martingale (OPEN), remainder_expectation (OPEN), remainder_proxy (OPEN), entropy_tensorisation (OPEN), entropy_proxy (OPEN), selfBounding_exponential (OPEN), one_sided_exponential (OPEN), negative_restriction (OPEN), partition_estimate (OPEN).
* Setting/Equilibrium.lean: mu_probability (OPEN), thermalNorm_facts (OPEN), potential_bounds (OPEN), equilibrium_regular (OPEN), referenceFlow_facts (OPEN), torus_equilibrium (OPEN), trap_equilibrium_example (OPEN).
* Setting/Geometry.lean: wrapVec_mem_cell (PROVED).
* Setting/Law.lean: attraction (OPEN), repulsive_entropy (OPEN), paths (OPEN).


## 2026-12-23 — Phase 1
GATE E1 READY

Source base d8972f1f8bb535e895d8e534bde940ef01008cee; Part D D1 checkpoint 434fe464616c5bbb06785d76f361bd74099cbc37. Current report is in enclosing E1 commit.
PLAN.md inventories all claims and dependency groups; AUDIT-TEX.md checks each argument, including proof of needed entropy tensorisation/resampling, actual Green construction/PSD, stopped law and Gaussian cancellation. DECISIONS.md proposes exact geometry, density, lifetime and entropy conventions. STATEMENT_ISSUE: rem:fixed must handle coincident prescribed positions (recommend explicit distinct hypothesis for this intermediate remark, or +infty potential giving zero negative exponential). No headline counterexample found. All proof nodes OPEN; no Lean files or axiom checks at this phase. Recommend approval of conventions and priority K1,F1/F2,P4,K3,A5. Await D1 decision in main ORDERS.md; do not begin D2 or E2 without approval.

### P — Flow FA, FB, 2026-12-24
All FA1–FA5 and FB1–FB3 proved in
`ThermalChaos/Infra/Flow/{Local,Lifetime}.lean`, namespace
`ThermalChaos.FlowProofs`. Neither imports the open Flow.lean.
FA2 follows directly from the TorusGreenSpec (or the fallback zero
function in the absence of a spec), and the smooth Euclidean norm
off zero; it does not depend on an open Green theorem.
FA3 proves full smoothness including the trap force.
FA4 uses a uniform positive local step on each compact collision-free
set (adapted from checked Part C's autonomous-noise-free Picard
argument), which will also give FC5. FA5 uses the compact union of
the two actual trajectory images and Gronwall.
FB proves canonical value/trajectory and the sSup equivalence even
for nondistinct initial states (needed by the frozen library statement).
`fa_assembled` and `fb_assembled` are the exact conclusions of
`local_particle_flow` and `lifetime_facts` respectively; the chief
can close them with the corresponding one-line calls.
Build: `lake build ThermalChaos.Infra.Flow.Lifetime` succeeded
(6504 jobs). All 22 declarations, including the shared lifted
definitions and helper/assembly lemmas, pass #print axioms,
only [propext, Classical.choice, Quot.sound]. Next FC.
## 2026-12-24, 09:32 UTC, W1: GB3 proved

`ThermalChaos/Infra/Torus/Newton.lean`: `gb_inv_radius_distribution` (exact plan statement) compiled with pinned Lean 4.37.0; #print axioms gives only propext, Classical.choice, Quot.sound. The proof uses the smooth exterior Newton potential `invRadius-localNewton`, whose Laplacian is `-localSource`, and the known mass 4π of the source. Scaling, compact-support Green identity (also axiom-clean), and dominated convergence close the distributional identity without a spherical boundary theorem. Next GB5–GB7.

## 2026-12-24, 09:35 UTC, W1: GB5 proved

`Infra/Torus/Green.lean`: `gb_exists_spec` compiled; standard axioms only. Construct `gbNormalized` from the existing Fourier potential and replace the lattice values by 0. GB3 plus compact cutoff on the periodic test gives the local Newton distribution; GB2 and GB4 give cancellation with the smooth correction, and all seven other spec fields are shown. Next GB6–GB7.

### P — FC checkpoint, 2026-12-24
`ThermalChaos/Infra/Flow/{Energy,Exit}.lean` builds (6530 jobs,
`lake build ThermalChaos.Infra.Flow.Exit`); all 19 declarations
pass #print axioms [propext, Classical.choice, Quot.sound].
FC1 `fc_shift_invariant`, FC2 `fc_hamiltonian_project`,
FC5 `fc_exit`, FC7 `fc_position_bound` proved exactly.
FC3 `fc_energy_const_of` needs only the evenness clause of green_bounds.
The actual derivative is computed termwise, with an explicit
ordered/unordered pair cancellation lemma and oddness of the gradient.
FC4 `fc_velocity_bound_of` needs the absolute Green bound and
distance-zero equivalence; FC6 `fc_compact_set_of` needs distance
continuity and the same zero equivalence. These are exact library
proof inputs of the separate Green/geometry blocks, not new hypotheses
in any frozen theorem. The wrapper `fc_finite_lifetime_close_of`
assembles the entire frozen finite_lifetime_close conclusion from
these four checked-library interfaces, with no other proof input.
In FC5 the uniform compact restart at max(L/2,L-h/2), strictly before
the finite lifetime L, extends the trajectory past L by gluing the
two one-sided derivatives. This avoids having to construct a limiting
configuration. The generic gluing lemma is copied with provenance
from Part C, ODE/Continuation.lean.
Once green_bounds and geometry_facts are checked, the three
conditional interfaces and finite_lifetime_close close directly.
No use of Infra/Flow.lean or sorryAx. Next FD as ordered.
## 2026-12-24, 09:39 UTC, W1: GB6–GB7 and K1 Green wrappers proved

`gb_spec_unique`, `gb_spec_neg`, `gb_torusGreen_exists_unique`, `gb_torusGreen_facts`, `gb_torusGreen_poisson_off` all compile and #print axioms each gives precisely propext, Classical.choice, Quot.sound (also rechecked GB5 after factoring explicit witness). Uniqueness extends difference smoothly across lattice, uses ΔH as test and centered-cell positivity, then periodic harmonic constancy. Reflection uses the reflected Ioc fundamental cell. Chief can close the three identically stated root declarations in Infra/Green.lean by the corresponding qualified `ThermalChaos.GreenProofs.gb_...` lemmas, importing Infra/Torus/Green.lean. No root statement file edited. Next GC1–GC4.

### P — FD1–FD4 checkpoint, 2026-12-24
`ThermalChaos/Infra/Flow/{Regularized,RegularizedPath}.lean` build
(6534 jobs, `lake build ThermalChaos.Infra.Flow.RegularizedPath`).
All 14 declarations' transitive axioms are exactly
[propext, Classical.choice, Quot.sound].
FD1 `fd_reg_acc_of` is obtained by Lipschitz extension of the actual
gradient on the separated region, where the Green first/second
derivative bounds give a global Lipschitz-on-set bound (close pair:
use convex ball avoiding collisions; distant pair: use bounded
gradient). Mathlib's `LipschitzOnWith.extend_finite_dimension` avoids
any need to differentiate the periodic distance at cell/antipodal
seams. The frozen FD1 interface and FD2 only require Lipschitz
acceleration, not a smooth regularisation. Inputs: exactly the
Green derivative bounds and GA4 distance Lipschitz/zero-test clauses.
FD2 `fd_reg_flow` proved unconditionally: Part A Hamiltonian-flow
Liouville theorem via the split CLM, autonomous flow and inverse.
FD3 `fd_agree_of`, FD4 `fd_exhaust_of` use only the distance
continuity and zero-test interface from GA4. Also checked
`fd_regular_agreement` (strictly separated actual trajectory agrees
with the chosen regularized flow by global Lipschitz uniqueness),
and the compact uniform margin and endpoint extension.
Next FD5 (open survival slices and relative continuity).

## 2026-12-24, 09:49 UTC, W1: GC1–GC4 all proved

`Infra/Torus/Bounds.lean`: exact statements `gc_torus_bounds`, `gc_trap_bounds`, `gc_cell_translate`, `gc_row_power` compile independently with pinned Lean; all four #print axioms return precisely propext, Classical.choice, Quot.sound. Torus near/far via the actual centered representative; gradient and higher derivative periodicity are proved. Row bounds use centered-cell integrability and translated/reflected fundamental domains for torus, radius-one near cutoff and density mass for trap. No use of outstanding `geometry_facts` or `mu_probability`. Next optional closing helper for `green_bounds`.
### P — FD5 and FD6 checkpoint, 2026-12-24
`ThermalChaos/Infra/Flow/{Open,Measurable}.lean` build successfully
(6538 jobs). All seven declarations pass #print axioms
[propext, Classical.choice, Quot.sound].
FD5 `fd_lift_open_continuous_of`: construct the open set as the
union of patches with rational radii 1/(n+1) and real positive
horizons, using compact tube lemma for strict pair separation.
The actual survival domain is its intersection with nonnegative
time; relative continuity is equality with the regularized flow
on a patch around each surviving point. The only inputs are FD1
and distance continuity/zero-test.
FD6 `fd_cell_measurable_of`: canonical lift is continuous;
the live lift is the piecewise continuous regularized-patch flow
on the measurable survival set, and initial state outside it.
Composition with measurable projection and inclusion into the
killed space proves joint measurability. Lifetime is measurable
from the exact survival equivalence for all initial configurations.
The only explicit inputs are FD5 and measurable projection (GA5).
No open theorem imported. Next FD7–FD11.

## 2026-12-24, 09:51 UTC, W1: green_bounds root closure ready

`Infra/Torus/BoundsAssembly.lean`: `ThermalChaos.GreenProofs.green_bounds_proof` exactly the frozen root conclusion, compiled with only propext, Classical.choice, Quot.sound. Chief may import this file and replace root proof by `exact GreenProofs.green_bounds_proof g hg`. No statement file edited. FC3/FC4 and P can now use the bound. Next GD, GE.

## 2026-12-24, 09:57 UTC, W1: GD2 and GD3 proved

`Infra/Torus/Mollifier.lean`: `gd_eta_facts`, `gd_nu_facts` exact plan statements compiled; both #print axioms standard only. Bump smoothness via expNegInvGlue; mass by Haar scaling; convolution smoothness, compact support, mass and radial invariance via reflection. These are available immediately for GF and GE. GD1 remains; pursuing cylindrical shell proof (or a shorter radial argument).
### P — FD7–FD10 checkpoint, 2026-12-24
`ThermalChaos/Infra/Flow/{Symmetry,Volume}.lean` build successfully
(6542 jobs). All fourteen declarations pass #print axioms
[propext, Classical.choice, Quot.sound].
FD7 permutation symmetry, FD8 time reversal, FD9a lift injectivity,
FD9 cell injectivity are unconditional and exactly the frozen
statements. FD9 torus argument shifts the genuine path by a
per-label lattice vector, then uses lift injectivity; two canonical
cell points cannot differ by a nonzero lattice vector.
FD10 `fd_lift_volume_of` uses only FD1 and the geometry distance
clauses as explicit proof inputs. A measurable subset of the
survival domain is a countable union of regularized patches,
disjointified before taking images. On each patch canonical flow
equals the globally invertible, volume-preserving flow, so image
measurability and volume follow from its inverse; injectivity
keeps disjoint patch images disjoint. No monotonicity assumption
on arbitrarily chosen extensions. FD11 descent is next.

### P — FD11 descent checkpoint, 2026-12-24
`Infra/Flow/Descent.lean` builds (6544 jobs); all seven new
declarations print only propext, Classical.choice, Quot.sound.
`fd_descent_of` establishes measurability and measure equality
for injective projection of an arbitrary measurable lifted set.
Partition the lifted torus into disjoint integer-shifted cells,
translate each piece using product Haar invariance, and use
injectivity to ensure disjoint projected images. Trap projection
is the evident inverse of lift. Only GA cell/project clauses
are explicit inputs. Next discharge the conditional interfaces
with actual Green and geometry proofs and assemble flow volume.

### P — exact FC/FD closure checkpoint, 2026-12-24 10:01 UTC
`Infra/Flow/{VolumeAssembly,Assembly}.lean` build successfully
with the genuine GA and GC proofs from main (6910 jobs).
All 17 new public theorems have transitive axiom list exactly
[propext, Classical.choice, Quot.sound].
Chief can import ThermalChaos.Infra.Flow.Assembly and close:
- finite_lifetime_close: exact FlowProofs.finite_lifetime_close_proof g hg s N hN Z hd hf
- flow_measurable: exact FlowProofs.flow_measurable_proof g hg s N hN
- flow_volume: exact FlowProofs.flow_volume_proof g hg s N hN t ht
Exact FC3,4,6; FD1,3,4,5,6,10,11 are now unconditional.
Exports FlowProofs.liveLift_distinct, FlowProofs.live_distinct
(on canonical lift of liveFlow), and FlowProofs.flow_energy_const
(Hamiltonian on the canonical liveFlow), without equilibrium inputs.
Flow volume assembly proves image-measurability and volume for
every measurable subset of the survival domain, then derives
inverse measurability by preimage identity and restricted
MeasurePreserving by image equality. No statement file imported.
Next FE (excluding FE6 owned by haikuC59).

## W1, 2026-12-24 10:07 UTC: GD1 and exact GD assembly complete
Three verified files: Infra/Torus/ShellCalculus.lean (two scalar changes of variables and the exact vertical integral), Shell.lean (rotation, measure-preserving cylindrical coordinates, radial reduction, integrability and Fubini; gd_newton_shell), MollifierAssembly.lean (gd_euclidH_facts and mollifier_facts_proof with the exact frozen conclusion).
Newton shell identity holds for every bounded, nonnegative integrable radial density; no measurability of its trace on a particular line needs to be assumed. The positive-radius weight is integrable by Haar radial integration, and Fubini uses an explicit integrable majorant after the vertical integral. At x=0 the identity is immediate; the Euclidean short part is zero there by definition.
Pinned Lean successfully checked all three files. #print axioms on gd_cylindrical_radial_change, gd_vertical_integral, gd_newton_shell, gd_euclidH_facts, mollifier_facts_proof gives only propext, Classical.choice, Quot.sound. Chief may import ThermalChaos.Infra.Torus.MollifierAssembly and close mollifier_facts with GreenProofs.mollifier_facts_proof a ha.
Continuing GE, without changing frozen statements or root files.

## W1, 2026-12-24 10:12 UTC: GE1, GE3, GE5 and convolution Laplacian checked
- SplitSmooth.lean: ge_smooth, local integrability on trap and on torus via a shifted half-open fundamental cell.
- SplitShort.lean: ge_short_props (exact blueprint), periodisation via the lattice subgroup and the nearest representative, radiality and evenness.
- SplitRows.lean: ge_short_rows (exact blueprint), sharp truncated integrals with constant 8πM, via geNear_cell and geNear_row.
- SplitLaplacian.lean: general ge_conv_lap, differentiation twice under compactly supported smooth convolution (no distributional assumptions), ge_smooth_eq_conv.
Pinned Lean and #print axioms on all four named exports: propext, Classical.choice, Quot.sound only.
Remaining GE2 uniform C/a and GE4 torus split identity (analytic plan: use ge_conv_lap, unfold periodisation and distributional equation, smooth correction across lattice, periodic harmonic constancy). Work continuing.
### P — FE1 and FE9 checkpoint, 2026-12-24
`Infra/Flow/Laws.lean`: exact generic finite product density
`fe_pi_withDensity` and periodic acceleration identity
`fe_accel_wrap` build (6912 jobs); both have only the three
standard axioms. Next FE2–FE5, FE7–FE8 and FE10.

### P — FE7 likelihood checkpoint, 2026-12-24
`Infra/Flow/Likelihood.lean` proves `fe_canonical_formula`
and exact `fe_likelihood`. The algebraic identity is valid even
without positivity of the normalization (no division of densities);
the likelihood exponent is derived by conserved Hamiltonian.
Build: 6914 jobs; both #print axioms lists are exactly
[propext, Classical.choice, Quot.sound]. Chief may close
flow_likelihood using FlowProofs.fe_likelihood (check binders).

### P — FE5 checkpoint, 2026-12-24
`Infra/Flow/Correction.lean`: `fe_pair_add`, `fe_pair_const`,
and exact `fe_B_identity` compile (6912 jobs), each with
only propext, Classical.choice, Quot.sound. The correction
identity is purely algebraic, based on FC ordered-pair counting.

### P — FE2 checkpoint, 2026-12-24
`Infra/Flow/Diagonal.lean`: exact `fe_diagonal_null` and three
helpers, all four checked (6914 jobs; three standard axioms).
Collision in the canonical cell implies equality of the two
position coordinates. Split off one label via the measurable
finite-product equivalence; Fubini reduces to a position
singleton times all velocities, of zero measure.

### P — FE3, FE4 and B_correction root closure, 2026-12-24
`Infra/Flow/{Probability,CorrectionBounds}.lean` build (6926 jobs).
All eight public declarations have only propext, Classical.choice,
Quot.sound. Exact root closures are
`FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN`
and `FlowProofs.B_correction_proof g hg Cρ hC`.
The actual phase law is a probability by Fubini and Maxwellian
normalization. The Gibbs a.e. identity lifts through the product
law by evaluation, not pointwise replacement of the input density.
The B bound is 3 U₀/2, using the actual checked FE6 and mu probability.
FE7 also supplies both clauses of flow_likelihood:
`fun t Z hs => ⟨FlowProofs.flow_energy_const g hg s t Z hs,
FlowProofs.fe_likelihood g hg s β Cρ hβ hCρ ρ heq N hN t Z hs⟩`.
Remaining FE8 and FE10.

## W1, 2026-12-24 10:15 UTC: GE2 checked
SplitBound.lean proves ge_smooth_bound (exact blueprint), via nu ≤ D/a³ and the sharp translated truncated integral 8πa² on the centered cell (torus) or whole space (trap). Uniform C/a with C independent of a. Pinned Lean and #print axioms: propext, Classical.choice, Quot.sound only. Only GE4 and final assembly remain.
### P — FE8 sublaw root closure, 2026-12-24
`Infra/Flow/Sublaw.lean` builds (6926 jobs), five new theorems,
all with precisely propext, Classical.choice, Quot.sound.
Chief may close `sublaw_density` by
`exact FlowProofs.sublaw_density_proof g hg s β Cρ hβ hCρ ρ heq N hN t ht G hG hs`.
Restriction of the full volume-preserving map to G is handled via
the measurable inverse and its image preimage identity; no global
injectivity or global nonsingular flow assumed. Change of variables
uses measurable density composition and the likelihood identity
only on G. Remaining FE10 (path events).

### P — FE10 checkpoint, 2026-12-24 10:14 UTC
`Infra/Flow/{Events,PathEvents}.lean` builds (6916 jobs);
all 13 public declarations have exactly propext, Classical.choice,
Quot.sound. Unconditional `fe_close_events` and `fe_tagged_events`
use the compact time interval subtype and the closed projection
onto the surviving-config subtype. No rational mesh artifact.
`fe_compact_sup_meas` proves measurable attained maxima of a
jointly continuous real function on compact nonempty time domain.
`fe_gradient_meas`, `fe_accel_meas`, `fe_E_meas` use actual
globally measurable derivative (including junk value).
`fe_path_integral_meas` uses Fubini measurability and FE9, with
no extra regularity hypothesis. `fe_path_events_of` has exactly
the target clauses plus the single library input
`Continuous (fun p : ℝ × LiftPhase => referenceLift g s ρ p.1 p.2)`.
This is clause 2 of referenceFlow_facts (another team's pending
proof); once that is available, discharge it and close exactly:
`FlowProofs.fe_path_events_of g hg s β Cρ hβ hCρ ρ heq N hN T C b hT
 (referenceFlow_facts g hg s β Cρ hβ hCρ ρ heq).2.1`.
Do not close via an open theorem. All remaining FE content is
proved except this one dependency, and no frozen statement changed.

### P — ED1–ED3 checkpoint, 2026-12-24 10:17 UTC
Stopping blueprint was not yet on main when FE10 was pushed,
so per A's 10:13 order proceeding with ED. 
`Setting/Equilibrium/Reference.lean` builds (6918 jobs); all
four new declarations have only propext, Classical.choice,
Quot.sound. ED1 `ed_E_lipschitz_of` uses precisely EC potential C²
and uniform fderiv E bound. ED2 `ed_reference_flow_of` and
`ed_reference_exists_unique_of` give unique actual chosen flow,
joint continuity, global Liouville and two-sided inverse from
that Lipschitz bound. ED3 `ed_lift_invariance_of` uses the EC7
stationarity clause and canonical density C¹ to integrate the
derivative exactly and apply Part A density transport. This
also supplies the only missing dependency of FE10 as soon as EC6
is proved. ED4 canonical cell descent next, unless stopping
blueprint becomes available in accordance with orders.

## W1, 2026-12-24 10:19 UTC: GE4 and complete green_split proved
SplitPoisson.lean: Euclidean convolution Laplacian = -4πν; periodic convolution Laplacian = 4π(1-ν_per), via compact-support differentiation, unfolding against periodic factors, and the checked distributional Green equation.
SplitIdentity.lean: Δ short = 4πν_per off lattice. The difference G - smooth - short extends smoothly at each lattice point using the singular decomposition, is periodic and harmonic everywhere (continuous Laplacian and a.e. off-lattice identity); periodic harmonic constancy gives exact split. Trap c=0. The final green_split_proof is VERBATIM the frozen conclusion of Infra/Green.lean, including row integrability, measurability, all pointwise bounds, support, and evenness. Chief can import ThermalChaos.Infra.Torus.SplitIdentity and close green_split by GreenProofs.green_split_proof g hg Cρ hC.
Pinned Lean passed both files; #print axioms ge_trap_smooth_lap, ge_torus_smooth_lap, ge_short_lap, ge_torus_split, green_split_proof yields only propext, Classical.choice, Quot.sound. GE completely closed. No root files modified. Available for next orders.
### P — Stop block first checkpoint, 2026-12-24 10:21 UTC
Stopping plan appeared while ED1–3 were being checked, so switched
to Stop as requested. `Stop/Shared/Ball.lean` proves the exact
`ball_integral` shared estimate (and six helpers), using the
centered fundamental domain on the torus and the genuine radial
integral on the ball of radius 2b. The constant is
Cρ·4π·2^(3-p)/(3-p); no cutoff-dependent loss.
`Stop/Time/Basic.lean` proves five lemmas: initial distinctness,
stop bound from an alive event, strict inequality before finite
lifetime on InitGood, universal τ≤lifetime, and monotonicity in M.
Both modules build (6920 jobs), all 12 declarations have only
propext, Classical.choice, Quot.sound. No statement files imported.
Next attainment, initial positivity, measurability and symmetry
of stopTime; closedness of L and R along live paths requires the
ongoing split-kernel/smooth Green inputs.

### P — Stop attainment and measurability helper interface, 2026-12-24
`Stop/Time/{Attain,Measurable}.lean` builds (6942 jobs),
all six declarations print only standard axioms. Attainment is
via any alive stopping candidate as a compact time horizon:
minimize the closed stop set on it, then all later candidates
have larger times. Positivity follows by excluding a stop at
time zero. Measurability uses a countable rational family of
compact alive tubes and strict ENNReal sublevel sets, avoiding
false rational sampling of closed equality events.
Only initial L/R measurability and tube closedness are inputs.
Per A's latest orders switching immediately to ED4, then ST-0,
then remaining ST-2. Main merged, global heartbeat override
already removed by A.

### P — ED4 and referenceFlow_facts interface, 2026-12-24 10:29 UTC
`Setting/Equilibrium/{ReferenceDescent,ReferenceAssembly}.lean`
build (6932 jobs). All 14 new declarations have only
propext, Classical.choice, Quot.sound.
ED4 uses the checked N=1 lift/projection measure descent,
rather than a second weighted lattice tiling argument. The
genuine reference flow commutes with lattice shifts (global
uniqueness and periodic force), so canonical referenceFlow
is a measurable bijection preserving phaseMeasure. The canonical
Gibbs density is constant along it by EC7 and periodicity;
the a.e. input Gibbs equality identifies phaseLaw with this
density. The resulting `EquilibriumProofs.referenceFlow_facts_of`
has exactly the frozen conclusion, taking only EC6 (potential C²,
positive B and derivative bound, canonical C¹) and EC7
(stationarity derivative) as explicit library inputs.
Once EC6/7 are proved, referenceFlow_facts and consequently
path_events_measurable can both close unconditionally. No
open theorem file imported. Next ST-0 per the latest order.

### P — ST-0 product law / conditioning checkpoint, 2026-12-24
`Stop/Shared/{MarkLaw,Symmetry,LawSplit}.lean` build (6944,
6956 jobs). All 12 theorem declarations print only standard axioms.
`initialLaw_split` is exact, via a Maxwellian/position product
density and Fubini. Generic `lintegral_pi_update` disintegrates
one coordinate of an arbitrary finite sigma-finite product into
a Dirac-marked product. `markLawOn_update`, `markLawOn_ae`,
`markLawOn_prefix` support conditioning arbitrary labels rather
than assuming endpoints are already prefix marks. Symmetric
unordered pair sums, Bkernel, Rval and Pfun relabelling are proved
(the last takes evenness of hKernel, discharged from Green).
Next assemble marked_pair using uniform ball bound and RowEstimate.

## W1, 2026-12-24 10:37 UTC: ST-3 scalar variation checked
Cloud workspace was reset after GE4, but all prior proof files are on main. Reinstalled pinned Lean and Mathlib cache, rebuilding needed Part A/E dependencies.
Stop/Smooth/VariationReal.lean proves exact lev_real (right-derivative FTC, measurable threshold restriction and ENNReal lintegral). #print axioms: propext, Classical.choice, Quot.sound only.
Remaining ST-3 files drafted locally and being compiled: smooth bounded gradient and derivative, flow exit, Gaussian linearization of squared row sum via Hoeffding and independent products, including marked bounded bias. No unchecked source pushed. Then CH-1 per orders.
### P — ST-0 complete, 2026-12-24 10:42 UTC
`Stop/Shared/{MarkPair,MarkPairBound,MarkedPairAssembly,ExitMarkov}.lean`
build (6954 jobs), all 15 new declarations checked with only
propext, Classical.choice, Quot.sound. Exact `marked_pair` retains
the full exponent interval [0,3/2] (indeed the ball estimate covers
every p<3). No Hölder loss: condition on one free endpoint, or both
if both are free, using `markLawOn_update`. The enlarged marked set
has cardinal k+1 or k+2; permute to prefix and apply RowEstimate (1)
at λ=σβ. The final one-coordinate integral is exactly bounded by
C q³ using the local-ball estimate, not a weaker power.
`exit_markov_of` is the audited blueprint proof with only
`Measurable (stopTime ...)` as an explicit library input;
all other dependencies use actual closed Flow proofs. Thus ST-1,
ST-3 and ST-4 can import the shared lemmas without waiting for
ST-2; once stopTime_facts is closed, discharge its measurability
clause. Next ST-2 per A.

## W1, 2026-12-24 10:44 UTC: ST-3 two frozen statements and Gaussianized row estimate proved
Stop/Smooth/Derivative.lean proves L_derivative_proof (exact frozen statement), smoothRowPotential_gradient, periodic lifting and continuous gradient. Stop/Smooth/Variation.lean proves L_exit_variation_proof (exact frozen statement) using lev_real, without assuming stopTime_facts: live trajectory up to attained exit is enough. Chief may import these files and insert exact wrappers.
Gaussian.lean proves gauss_mgf_vel and single-velocity mgf by completing the square and finite product. RowMGF.lean proves generic row_vector_square_mgf using Mathlib scalar Hoeffding and Gaussian linearization/Tonelli, avoiding tail-layer-cake and coordinate decomposition. All six named theorems verified with pinned Lean; #print axioms only propext, Classical.choice, Quot.sound. Remaining L_gradient_moments assembly under marked/independent position laws being checked.
### P — ST-2 complete, 2026-12-24 10:44 UTC
`Stop/Time/{Closed,Kernels,Smooth,Symmetry,Assembly}.lean` build
(6990 jobs). All new declarations print exactly propext,
Classical.choice, Quot.sound. Exact root closure:
`exact StopProofs.stopTime_facts_proof g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA`.
Also exact `StopProofs.exit_markov` now discharges the previous
measurability input, so ST-0 is unconditional.

Important all-N point: `hKernel_radial` proves the capped
kernel is exactly (max(r,q))⁻¹ minus the radial Euclidean smooth
potential, for EVERY N≥2, including r=0 and q>2a. The eventual
split-kernel bounds alone cannot supply stopTime_facts here.
Continuity of R is a finite maximum of continuous lifted
distance rows; smooth L uses the actual bounded smooth kernel,
dominated convergence for the row potential and periodicity
under wrapping, never continuity across cell seams. StopEvent
is closed on each compact surviving time tube; the compact
attainment and measurable sublevels from the previous checkpoint
apply. Symmetry handles both orientations of unordered pairs.
No assumptions added to the frozen conclusion. Next PT-1
as ordered (E_periodic_lipschitz first).

### P — remaining ST-0 arithmetic exports
`Stop/Shared/Arithmetic.lean` imports only Stop definitions,
copies the auditor's seven checked TW/Chernoff proofs.
Build (6508 jobs), all print only standard axioms.

## W1, 2026-12-24 10:47 UTC: ST-3 all three frozen statements completed
Rows.lean proves row_marked_exponential even with up to two arbitrary marked positions, conditioning via piFinSuccAbove and treating marked summands as bounded bias. Moments.lean proves lg_row, lg_marked, and the exact frozen L_gradient_moments_proof. Uniform vector square-exponential estimate uses Gaussian linearization, scalar Hoeffding and finite product Fubini; Jensen and exact Maxwell mgf then give all four clauses. No assumptions beyond the frozen conclusion. #print axioms row_marked_exponential, lg_row, lg_marked, L_gradient_moments_proof: only propext, Classical.choice, Quot.sound. Chief can import ThermalChaos.Stop.Smooth.Moments and close using StopSmoothProofs.L_gradient_moments_proof g hg β Cρ a hβ hCρ ha ha'. Previous Derivative/Variation exact wrappers likewise checked. ST-3 complete; proceeding CH-1 (Chaos/Prelude) per 10:33 order.
### P — PT-1 first checkpoint, 2026-12-24
`Paths/Force/Basic.lean` builds (6952 jobs): eight declarations
have only propext, Classical.choice, Quot.sound.
`E_periodic_lipschitz_of` retains the constant uniform in
equilibrium and takes only the actual EC6 input (potential C²
and uniform derivative bound); periodicity is unconditional.
`gradPotential_eq` exact via checked EB gradient derivative.
`yforce_bounded_measurable` exact for all N≥2, no distinctness
assumption; the cut kernel is bounded for positive cutoff.
Next force replacement, radial moments, near/far error bounds.
## W1, 2026-12-24 10:52 UTC: CH-1 conditioning and STATEMENT_ISSUE
Conditioning.lean proves exact tv_map_conditioned_le using the common submeasure (μ.restrict G).map f: its total mass is μ(G), hence both TV distances to the probability pushforwards equal 1-μ(G), and the triangle inequality yields the desired half-L¹ bound. #print axioms standard only.
STATEMENT_ISSUE: blueprint ChaosProofs.lean ce_arith is FALSE as written: the universal polynomial bound for every 1 ≤ j ≤ floor(κ log N) includes j=1 for all large N. Its LHS is ≥ C exp(-c)>0 whereas C' N^(-α)→0. The required and valid correction is the bound only at j = floor(κ log N); retain the uniform sum bound separately. No frozen statement needs changing. Seeking corrected helper after chief confirms. Other CH-1 proofs underway; then CH-2 per 10:49 order.

### P — PT-1 deterministic force replacement
`Paths/Force/Replacement.lean` builds (6954 jobs); all eight
declarations have only standard axioms. Exact root closure:
`exact PathsProofs.force_replacement_proof g hg Cρ hCρ`.
Replacing one coordinate affects its own row and one summand in
every other row. Cutoff norm control via Aterm (symmetric distance)
and the uniform reference potential gradient bound give
C=4K+2B, including coincident positions without assumptions.

### P — PT-1 radial and conditional moment checkpoint
`Paths/Force/{Radial,Row}.lean` build (6972 jobs); all seven
theorems print only standard axioms. `force_ball_mass`
gives cubic bound for all radii (small-radius ball integral,
probability bound for larger radius). `radial_tail_four_aux`
proves the sharp ∫1_{r≥d}r⁻⁴≤16B/d using dyadic shells,
no exponent/ε loss; `radial_tail_four` specializes it to μ.
`row_condition` is exact one-label Fubini by the finite-product
measurable equivalence and algebra of omitted index.
`iid_scalar_second` uses Mathlib's variance of iid sums to
give n E f²+n²(E f)². Next the Aforce moment and mean-force
assemblies.

### P — PT-1 force A second moment complete
`Paths/Force/Moments.lean` builds (6974 jobs), all five new
declarations print only propext, Classical.choice, Quot.sound.
`force_A_moment` is exact: conditional iid second moment,
sharp r⁻⁴ tail B/q, global r⁻² first moment B, and q(N−1)≤1,
give uniform B+B². No distinctness requirement on arrays.
This supplies the shared PT-2 ingredient immediately.

### P — PT-1 near-force contribution
`Paths/Force/{Near,NearAssembly}.lean` build (7010 jobs); all six
new declarations standard axioms. Exact `fe_near` proved at
ℓ=N^(-1/3), uniformly over all N≥2. The local inverse-square
integral gives O(ℓ) (including ℓ>1/2, using global row bound);
condition distinct labelled pairs and sum nonnegative terms
with q²N²=1. This also provides the near-error ingredient for
the far-field mean bias. Next far fluctuation and total mean.

### P — uniform reference force interface unconditional
Merged the now-closed EC proof. `Paths/Force/ReferenceLipschitz.lean`
builds (6970 jobs); exact `PathsProofs.E_periodic_lipschitz`
prints [propext, Classical.choice, Quot.sound], no sorryAx.
PT-3/PT-5 may import this actual proof.

### P — PT-1 centered far fluctuation
`Paths/Force/{CenteredRow,FarMoments,FarRow}.lean` builds (7020 jobs).
All seven declarations print only [propext, Classical.choice, Quot.sound].
Uniform far-field first and second moments C and C/ℓ, iid centered
vector row bound via the three scalar variances, exact ℓ³=q arithmetic
and omitted-self bias q give the conditional O(ℓ) estimate. Next global
row assembly and near-field bias.

### P — PT-1 full far estimate and bias
`Paths/Force/{FarAssembly,Bias}.lean` built; `row_meas`, exact
`fe_far`, and `far_bias` have only standard axioms. Integrating
the omitted-self iid row bound proves the full empirical average.
The mean truncation bias controls the singular core a.e. via
the checked gradient integrability and countable singular set;
no differentiation of the truncated kernel is needed.

### P — PT-1 force_error_mean closed
`Paths/Force/MeanAssembly.lean` and frozen `Paths/Force.lean`
build via `lake build ThermalChaos.Paths.Force` (7364 jobs).
The six new helpers and the actual `ThermalChaos.force_error_mean`
all print [propext, Classical.choice, Quot.sound]. Near + far +
mean core error yields C N^(-1/3) for all N≥2, with no change
to the theorem. Remaining PT-1: Efron-Stein and force_variance.

### P — PT-1 Efron–Stein complete
`Paths/Force/{VarianceProduct,VarianceTensor,EfronStein,Resample}.lean`
build (6980 jobs), all 21 declarations print only standard axioms.
Exact blueprint `efron_stein`: two-block variance subadditivity
from conditional Jensen and Fubini, induction over the product
via the measurable finite-index splitting, and exact factor 1/2
from the independent-pair difference identity. `integral_update_eq`
also proves coordinate resampling preserves expectation.

### P — PT-1 COMPLETE
`Paths/Force/{VarianceBound,VarianceAssembly}.lean` and frozen
`Paths/Force.lean` build (7376 jobs). Three helpers and all three
force root theorems print [propext, Classical.choice, Quot.sound].
Efron-Stein combined with deterministic replacement and uniform
Aforce second moments gives the exact `force_variance` O(1/N)
bound; fresh-coordinate expectation uses the checked resampling
identity. All PT-1 statements complete without statement changes.
Next initial_failure, PT-2, PT-5 per orders.

### P — initial_failure closed (ST-2 complete)
`Stop/Time/{InitialCover,InitialTail,InitialAssembly}.lean` and frozen
`Stop/Loss.lean` build (7348 jobs). Eight helpers and
`ThermalChaos.initial_failure` print only standard axioms.
Initial separation makes J=0, split_decomposition gives the deterministic
cover. Pair event uses cubic ball mass for all radii and finite union;
L and restricted D use the signed exponential moments, R uses N^-30.
The position marginal transfers to initialLaw. No small-M exception needed:
the Chernoff threshold (M−C₁)/2 may be negative. Moving to PT-2.
### W1 — 2026-12-24 11:29 UTC — CH-1 arithmetic core
- `Chaos/Prelude/ArithmeticCore.lean`: `ce_arith_uniform_impossible` and the corrected exact `ce_arith` (terminal-level power bound and uniform level sum) both checked with Lean 4.37.0, `autoImplicit=false`, `relaxedAutoImplicit=false`; `#print axioms` gives only propext, Classical.choice, Quot.sound for each. Correction is the one approved in ORDERS 10:54; no frozen statements changed.
- The cloud workspace reset again at 10:59; pinned toolchain and all 9211 Mathlib cache files are restored. Remaining CH-1 and CH-2 proof files are in progress, not committed until checked. 

### P — PT-2 fluctuation and singular near-field estimates
`Paths/Transfer/{Fluct,NearPointwise,NearWeighted}.lean` builds
(7258 jobs). All 16 new declarations print only standard axioms.
`fet_fluct_of` has the exact planned conclusion from the existing
position-only velocity transfer and L² weight interfaces, isolated
until their open root proofs are merged. The pointwise near bound
uses the fact that on ¬TwoClosePairs, S=q/r on a distinct close pair,
so the weight reduces to q^{1/2}r^{-5/2}; `closePower_row` integrates
this to O(q). Next empirical sum and actual stopped near transfer.
### W1 — 2026-12-24 11:35 UTC — CH-1 least-level layer cake
- `Chaos/Prelude/LeastLevel.lean`: `measurable_least_positive_level`, `least_positive_level_layer_cake`, kernel-checked in pinned Lean with standard axioms only. This pure Mathlib layer-cake argument covers the zero value when no positive level exists; no monotonicity is needed for the inequality over the top event. The exact `ce_structure` / `ce_layer_cake` wrapper is being compiled separately to avoid waiting on the rest of the stopping-time library.

### P — PT-2 stopped near and force-error transfer checked
`Paths/Transfer/{NearMean,Assembly}.lean` builds (7262 jobs), all ten
new declarations standard axioms. The near contribution uses the
actual row-1 moment with two marks (via checked marked_P_row), the unique
close pair on the stopped restriction, and the sharp q^{1/2}r^{-5/2}
radial integral. `fet_near_of` is conditional only on velocity_position
transfer. `force_error_transfer_of` proves the complete planned
N^{-5/12} error conclusion using PositionTransfer and ForceTransferL2
(existing velocity_integration and l2_bound), with explicit κ threshold.
It does not require common_event_mass: the commonLevel event is by
definition contained in the stopped event at t≤T. Next time integration.

### P — PT-2 time-integrated force error complete modulo upstream
`Paths/Transfer/TimeIntegral.lean` builds (7264 jobs), its three
declarations print standard axioms. The proof uses joint measurability,
Tonelli and Markov; finite integrated absolute error itself gives
Bochner integrability on the good event, so no separate continuity
hypothesis is needed. Explicit exponent 1/12.
`Paths/Transfer/RootInterface.lean` and actual frozen Compare roots
`force_error_transfer`, `force_integral_close` build (7424 jobs).
Their transitive print currently includes sorryAx solely through the
existing `velocity_integration` and `l2_bound` root proofs assigned
to other writers; `*_of` versions have standard axioms only. No new
sorries or changed frozen statements. On those two upstream closures
the root proofs will become unconditional. Proceeding with Motion.
### W1 — 2026-12-24 11:38 UTC — CH-1 long-time arithmetic
- `Chaos/Prelude/Arithmetic.lean`: exact `exp_Tlong`, `Tlong_pos`, `lt_loss_tendsto` compiled with pinned Lean and strict options, each `#print axioms` standard only. The time-loss estimate uses (M_N e^{AT_N} ≤ κ log N), the floor tends to infinity, and (log N N^{-1/2} → 0). Together with `ArithmeticCore`, the full CH-1 arithmetic is closed.

### W1 — 2026-12-24 11:42 UTC — CH-2 conditional means
- `Chaos/Entropy/ConditionedMean.lean`: `conditioned_ae_mem`, `conditioned_mean`, `conditioned_mean_le` checked with standard axioms only. Exact normalization of bounded nonnegative conditional expectations from the restricted `lintegral` estimate; this prepares `kl_on_common_set` independently of the still-building stopping and marginal modules. No frozen statement changes.

### P — Motion complete (T9a–d)
`Paths/Motion/{Trajectory,Flow,Laws,Path}.lean` and actual frozen
`Paths/Motion.lean` build (7440 jobs). All 35 new declarations and
four frozen roots print [propext, Classical.choice, Quot.sound].
The proof uses the exact common-translation acceleration, reversible
motion profiles, per-label lattice corrections for lift starts,
maximal lifetime/survival equivalence and uniqueness, measurable
bijections including cemetery, KL data processing both directions,
TV via Hahn decomposition under the same bijection, and phase-distance/
acceleration invariance. No equilibrium assumption added to
moving_path_invariance. All four statements completed unconditionally.
### W1 — 2026-12-24 11:44 UTC — CH-2 support-restricted variational bound
- `Chaos/Entropy/Variational.lean`: `gibbs_on_support` checked in pinned Lean, standard axioms only. The given Gibbs inequality is exactly the existing `PartitionProofs.gibbs_variational_proof` instantiated downstream. Correction to the route: use `f` on the support and `-n` elsewhere, then pass to the limit; using zero elsewhere would add the reference complement mass and would not yield the exact logarithmic constant. No frozen statement change.

### W1 — 2026-12-24 11:49 UTC — CH-2 conditional density
- `Chaos/Entropy/Density.lean`: `klLiveEmbed_meas` and `kl_live_density` compiled and standard-axiom checked. The conditioned law on the live space is the reference product with normalized likelihood density on the image, and its measurable all-alive embedding equals the killed conditional law; the reference measure is embedded by the same map. This uses the proved flow sublaw/inverse and avoids a global attractive Gibbs law.

### W1 — 2026-12-24 11:50 UTC — CH-2 entropy absorption
- `Chaos/Entropy/Absorb.lean`: `kl_absorb` compiled + standard-axiom checked. Given the exact conditional density and integrability of its logarithm, computes the KL by the log-likelihood ratio, applies the support-restricted Gibbs inequality, and absorbs half of KL; the exact bound is `2*(Λ*Cm+2*β*δ+log 2)+log Cr`. The Gibbs inequality input is the existing standard-axiom theorem; no frozen hypotheses changed.

### P — Compare complete modulo upstream
`Paths/Compare/{Forcing,GronwallAux,Gronwall,Probability}.lean` and
actual frozen Compare roots build (7442 jobs). Sixteen helpers and
`gronwall_comparison`, `forcing_eq_Y0` print standard axioms.
`paths_probability_of` also standard axioms: uses the input LossEstimate
directly (explicit floor/log arithmetic), the proved mean force, lift
Gronwall, and conditional force-integral estimate. The actual
`paths_probability` prints sorryAx only through the two existing
velocity_integration/l2_bound proofs. No new sorries. Gronwall gives
the stronger lift bound, useful for empirical paths (periodic distance
alone does not control lifts). Proceeding with Empirical and Sharp.
### W1 — 2026-12-24 11:52 UTC — CH-1 exact common-level wrappers
- `Chaos/Prelude/CommonLevels.lean`: exact `ce_structure`, `leastLevel_meas`, `ce_layer_cake` compiled with standard axioms only. Uses the proved `StopProofs.stopTime_facts_proof` and the checked least-level layer cake. The common event is measurable, symmetric, inside survival, with a positive least level at most the terminal level. Remaining CH-1: the marginal wrapper.

### W1 — 2026-12-24 11:54 UTC — checked independent long-time mass
- `Chaos/Long/Mass.lean`: exact `long_time_mass_proof` (wrapper for A14b) compiled and standard-axiom checked. Uses `LongLossEstimate` as its explicit frozen hypothesis, eventual positivity of the floor level, `Tlong_pos`, and `lt_loss_tendsto`. This independent arithmetic consequence is saved now; priority remains finishing CommonEvent as ordered.

### P — Empirical and Sharp assembly, checked
`Paths/Empirical/{IID,Assembly}.lean`, `Paths/Sharp/{DoubleIntegral,Probability}.lean`,
and the two frozen files build (7478/7470 jobs). All 12 new declarations
standard axioms (plus previously verified Compare and Motion). Empirical
Chebyshev handles an AE-strongly-measurable bounded path test directly.
The lift sup estimate uses double integration of the acceleration difference,
so it avoids the erroneous implication from a small periodic distance alone.
Both empirical root theorems have sorryAx only through existing headline
`paths` (still open). Exact `force_double_integration` standard axioms.
`paths_sharp_of` standard axioms; actual paths_sharp depends on existing
`force_mean_lower` and velocity_integration (latter now depends only on
the still-open transfer_estimate; l2_bound is standard axioms after merge).
No new sorries or modified frozen statements. The remaining P proof is
force_mean_lower, cone lower-bound and iid single-hit estimate.

### P — sharp lower bound: local density and iid single-hit checked
`Paths/Sharp/{LocalDensity,SingleHit}.lean` builds (6980 jobs);
all six new declarations print standard axioms. Uniform Gibbs
density lower bound on every fixed ball, with explicit normalisation
comparison; transfer to lower measure of measurable subsets.
`separated_mass_lower` and `iid_single_hit_lower` prove the
residual-independent two-set lower bound and sum of the disjoint
exactly-one-hit events, including the exact complement power.
Remaining geometric step: choose two tiny balls about opposite
directions at scale ℓ with μ-masses ≥p q, union mass ≤q/2 and
separation of q∇G contributions ≥d ℓ. This uses the checked Gibbs
lower bound and torus Green singularity decomposition.

### W1 — 2026-12-24 12:02 UTC — A12a common-event mass (compiled before workspace reset)
- `Chaos/Event/Mass.lean`: exact `common_event_mass_proof` compiled successfully in pinned Lean before the third cloud reset; recovered byte-identical draft from the post-compile checkpoint. Uses checked `ce_arith`, `ce_structure`, `ce_layer_cake` and explicit frozen `LossEstimate` hypothesis. No sorry or statement changes. The subsequent axiom-audit subprocess output was lost with the workspace; please run `#print axioms ThermalChaos.ChaosProofs.common_event_mass_proof` on integration. I am restoring pinned Lean for the independent audit. Root insertion is `ChaosProofs.common_event_mass_proof g hg s β Cρ a hβ hCρ hrow A hA hloss T hT`.
### P — force_mean_lower reduced exactly to geometric cone data
`Paths/Sharp/LowerAssembly.lean` builds (7304 jobs); all three
declarations (few_hit_complement, SharpConeData, force_mean_lower_of_cones)
have standard axioms. Complete iid/sum-of-rows assembly with explicit
constant c*d*p/8. Remaining geometric interface is now precisely
`SharpConeData`: a fixed positive-mass center region and two tiny balls
of μ-mass ≥p q each, union mass ≤q/2, and contributions separated
by d ℓ. Density lower bound and all probability arguments are already
proved. No extra hypothesis added to frozen force_mean_lower.

### W1 — 2026-12-24 12:02 UTC — finite likelihood bounds (compiled before workspace reset)
- `Chaos/Entropy/Bounded.lean`: all declarations compiled in pinned Lean, recovered unchanged from the post-compile checkpoint. Covers bounded centered kernel pair sums for any bounded kernel, fixed-N boundedness of D via radial capping, survival/strict non-stopping before the common horizon, and nonnegative measurable bounded J on the separation event. No sorries/statement changes. As with A12a, the cloud reset erased the axiom-audit output before I could collect it. Please audit the six declarations on integration; I am rebuilding the pinned environment for independent audits.
### P — ALL PART E ASSIGNED PROOFS COMPLETE
`Paths/Sharp/{ConeGeometry,ConeMeasure,ConeAssembly}.lean` and frozen
`Paths/Sharp.lean` build 7486 jobs. All 18 new declarations and
actual `ThermalChaos.force_mean_lower` standard axioms. The geometric
construction uses a fixed center ball inside the torus cell (or trap)
and two balls of radius θℓ about opposite ℓ-displacements. θ fixed
small makes union μ-mass ≤q/2; exact ball volume and Gibbs lower
bound produce ≥p q each. The Coulomb gradient coordinate signs,
bounded smooth periodic correction and q=ℓ³ give separation ℓ/16.
`force_mean_lower_of_cones` now instantiated with the fully checked
`sharp_cone_data`; no open obligation in the mean lower theorem.
All Sharp roots closed; paths_sharp transitive sorryAx remains solely
from the other-team transfer_estimate via velocity_integration.
Empirical roots likewise await headline paths. Moving to Part F P1.

### W1 — 2026-12-24 12:18 UTC — jump-weight pointwise domination
- `Chaos/Event/JumpDet.lean`: `jump_pair_dom_of` checked in pinned Lean; standard axioms only. On the no-two-close-pairs event, either every pair ratio is ≤1 and J=0, or the unique ratio >1 is the maximum S. Thus S^(1/2) J ≤ the sum of 3/2-power pair weights. Uses J=S−1 as supplied by the existing `StopProofs.jval_eq_sfun_sub_one`; no frozen statement change.

### W1 — 2026-12-24 12:19 UTC — checked long-time level-sum arithmetic
- `Chaos/Long/Sum.lean`: `lt_level_sum` kernel-checked, standard axioms only. The total level sum is uniformly bounded and the terminal loss is at most 1/2 for large N. The finite sum of the exp(−cj) terms is geometric; the remaining time-weight sum is bounded by Cκ(1+(2A)⁻¹)(log N)^2 N^(−1/2), which tends to zero. This independent arithmetic input is saved now while CommonEvent remains the priority.
### P — PT-7 moving profile (2026-12-24)
Implemented `ThermalChaos/Final/MovingHelpers.lean` and `Final/Moving.lean` without changing ClaimDefs. Inverse-translation preimage of the static good event preserves mass, symmetry and lifetime; conditioning commutes with this measurable equivalence, so the killed-flow pushforward and conditional entropy transform exactly. Close/tagged events are invariant even off survival; the path event uses equality on survival and death on its complement. One common C, α, N₀ works for both signs and every motion profile; the bounded factor (3/2)^α₀ handles enlargement in the close-event bound.

Verification: `LEAN_NUM_THREADS=4 lake build ThermalChaos.Final.Moving` succeeded (7516 jobs). `lake env lean /tmp/MovingAxioms.lean`: motionConfigEquiv, conditioned_map_equiv, moving_conditional_law, moving_attraction_of, motion_closeBad_iff, motion_taggedBad_iff, moving_npow, moving_attraction_mono, moving_paths_of and moving_claim_of all have precisely [propext, Classical.choice, Quot.sound]. The final `moving_claim : MotionClaim` uses the three static assemblies (attraction_of_lemmas, repulsive_entropy_of_lemmas, paths_of_lemmas), with their existing open dependencies: [propext, sorryAx, Classical.choice, Quot.sound]. No new sorry, axiom or hypothesis; `moving_claim_of` is the unconditional implication from the three already frozen paper claims. Part F next.

### W1 — 12:21 UTC — handoff requested under latest ORDERS
Please assign the free writer `jump_mean` **and** its explicit-time helper `lt_jump_mean` (the latter is needed by `long_time_entropy`), using the blueprint exact statements. I retain `likelihood_bound`, `kl_on_common_set`, `common_set_entropy`, `long_time_entropy`, `long_time_tv` and `marginal_tv_common_set`. The deterministic `ChaosProofs.jump_pair_dom_of` is already compiled/axiom-clean on W1 at e36d2c9, so the writer can use it with `StopProofs.jval_eq_sfun_sub_one`. Route: with top G subset of `{t<τ_M}`, use `velocity_integration` (1) with `Y=ofReal Jval`, pointwise multiply the bound by Pfun≥0, then the two finite sums of `marked_pair` at p=3/2,k=0 with `pm_zero`; total ≤C N²q³=C/N. This yields the exact explicit-time bound; fixed-T specialization chooses κ≤1/(12β(1+2exp(AT))) and N large enough that the floor ≥1. No unchecked code committed. I will cease editing the jump proof once transferred and can use it as a given dependency. The local cloud rebuild now has over 130 project modules cached.

### W1 — 12:27 UTC — checked likelihood bound
`Chaos/Event/Likelihood.lean`: `lt_likelihood_bound` and `likelihood_bound_proof` both compiled in Lean 4.37.0; #print axioms returns exactly [propext, Classical.choice, Quot.sound]. Close frozen likelihood_bound using ChaosProofs.likelihood_bound_proof g hg s β Cρ hβ hCρ A T hA hT and import Chaos.Event.Likelihood (root build is fetching additional Mathlib cache dependencies). Explicit time factor Λ(1+exp(AT)); no extra assumption. 

### W1 — 12:28 UTC — common-event marginals
`Chaos/Prelude/Marginal.lean`: both `marginal_tv_general` and `marginal_tv_common_set_proof` compiled against the pinned toolchain. Mixture TV plus symmetric product KL marginal bound, including the killed configurations. Frozen root insertion `ChaosProofs.marginal_tv_common_set_proof g hg s β Cρ T hβ hCρ hT ρ heq N hN C α hC G hG` with import `Chaos.Prelude.Marginal`. Chief can audit at merge. No changes in frozen statement.

### W1 — 12:29 UTC — checked common-set entropy analytic core
`Chaos/Entropy/Common.lean`: exact `kl_on_common_set` compiles. For fixed N the log density is integrable because B is bounded on the initial good event and at time t by L, bounded D, and J bounded away from close reach; level and jump means transfer by conditioning and the flow inverse; use the pm_positions pushforward for the truncated D exponential and kl_absorb, followed by KL data processing under the live embedding. The blueprint helper needs a∈(0,1/16), A≥0 for stop-time measurability, already present in every frozen downstream statement; no changes to those statements. No new axioms/sorries.

### W1 — 12:30 UTC — fixed-time entropy assembly
`Chaos/Entropy/Assembly.lean`: `common_set_entropy_of` compiles, with the exact frozen common mass, jump mean, likelihood bound as explicit hypotheses. These are instantiated by the corresponding frozen roots once the chief's jump writer finishes. Uniform in ρ and N, no additional hypotheses. Chooses a common κ, absorbs the bounded D exponential and jump means at all t∈[0,T].

### W1 — 12:31 UTC — long-time TV
`Chaos/Long/TV.lean`: `long_time_tv_of` compiled. Uses independent long_time_mass proof, common κ and N₁, marginal_tv_general with KL constant C√log N, choose η=ε²/(4C). Frozen root term `ChaosProofs.long_time_tv_of g hg β Cρ a hβ hCρ hrow A hA hloss (long_time_entropy g hg β Cρ a hβ hCρ hrow A hA hloss)`. No new assumptions in root.



### W1 — 12:34 UTC — growing-time entropy assembly (all retained Part E proofs complete)
`Chaos/Long/Entropy.lean`: `long_time_entropy_of` compiled, taking exactly the explicit-time `lt_jump_mean` conclusion as input. The logarithmic-time scale is L=√log N, terminal M=floor(κL); 3βκ≤1/2 gives exp[β(M+2ML)]≤√N. Uniform bounded mean of the least level from lt_level_sum, D exponential via row estimate and KL absorption yield entropy ≤ Ce L. Root close with `ChaosProofs.long_time_entropy_of g hg β Cρ a hβ hCρ hrow A hA hloss (ChaosProofs.lt_jump_mean ... )` after the transferred jump writer supplies that input (check precise args). Fixed-time root close with `ChaosProofs.common_set_entropy_of g hg β Cρ a hβ hCρ hrow A hA hloss T hT (common_event_mass g hg .attract β Cρ a hβ hCρ hrow A hA hloss T hT) (jump_mean g hg .attract β Cρ a hβ hCρ hrow A hA T hT) (likelihood_bound g hg .attract β Cρ hβ hCρ A T hA hT)`. All retained proof files checked and pushed. Moving to F P2 while waiting for chief's jump input.

### W1 — root closure
`Chaos/CommonEvent.lean` compiled after inserting `likelihood_bound_proof`; only the likelihood root and corresponding import changed. Audit confirms likelihood, kl_on_common_set, common_set_entropy_of, marginal_tv_general, marginal_tv_common_set_proof, long_time_tv_of have exactly the three standard axioms. Common_set_entropy root still awaits jump_mean.

### W1 — root closure
`Chaos/Marginals.lean` compiled with exact checked `marginal_tv_common_set_proof` replacing the single sorry. This also closes its dependent attraction_conclusion_of_common_set independently of any jump input. No frozen statement change.
