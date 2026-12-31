# Team D · Corollary 11

## First cycle, 2026-12-30

Started from main f6379273c, including the 20:42 orders. The first build is running.
The six Sol 6.2 writers and the auditor share three simultaneous subagent slots
in rotation. The prescribed setup script started an internal Lake update during
bootstrap. We interrupted it and used the checked-in revisions to populate the
cache. Both manifests and the toolchain are unchanged.

The family proof needs a spatial derivative estimate in addition to
`zlg_field` (ZlgField.lean, line 108), which controls the field values.
We are generalising the spatial and field estimates from ZflSpatial and
ZflField to `UniformSchwartz`, then applying linearity to the transported
envelope. The first gate is in progress. No contradiction of the manuscript
or the frozen statements has been found.

| Job | Status |
|---|---|
| D-1 | Open, fixed-radius kernels and spectral resolution |
| D-2 | Open, weighted backward equation |
| D-3 | Open, independent shells and weighted visits |
| D-4 | Open, pair sums, stopped approximation and lower-range microscopic bound |
| D-5 | Open, joint convergence and contiguity |
| D-6 | Open, projection and empirical process |
| Upper microscopic estimate | Awaiting Team C for the mixture |
| Coulomb | Conditional on `ZovMicro` for the mixture by `zov_corollary` |

No new heartbeat overrides. The definitive list of skeleton inputs will follow
after the first gate compiles.

## Second cycle, 2026-12-30 21:34 UTC

The D-4 to D-6 dependency audit is in PLAN-ZERO-2.md. The branch includes
the new Team C interface from main 168271cfa. We will use the two conclusions
of `cut_micro_mixture` directly. Its signed, transport and assembly estimates
remain with Teams E, B and C respectively.

| Job | Compiled results and outstanding work |
|---|---|
| D-1 | Open. `ZsbLayers` specifies the common Lebesgue space and fixed-radius comparison. |
| D-2 | Open. The new spatial and field regularity lemmas use only uniform Schwartz bounds. |
| D-3 | Open. The shell estimate averages both endpoints. |
| D-4 | Open. The source defect needs the product first-moment estimate and the lower-range microscopic construction. |
| D-5 | `zsb_likelihood_contiguity` is proved conditional on the empty-test joint limit, including the zero-particle case. The limit remains open. |
| D-6 | Path measurability, TV comparison, transfer of weak limits and outer probabilities are proved. Projection and the adjoint residual remain open. |
| Coulomb | Conditional on Team C's `cut_zov` conclusion for the score family. |

The first build is still running. The drafted skeleton uses `ZsbKernels`,
`ZsbBackward`, `ZsbShells`, `ZsbPairs`, `ZsbCLT`, `ZsbProjection`,
`ZsbCutCoulomb`, and `cut_upper_family`. These names are provisional
until the gate compiles. The twenty new theorems already pushed were
checked individually with `#print axioms` and use only the allowed three.
No new heartbeat overrides or counterexamples.

## Third cycle, 2026-12-30 21:49 UTC

The initial build succeeded, including ZeroDensity and ZovZero. D-1's
`zsk_uniform_eLpNorm` gives uniform time convergence from pointwise
uniform convergence and a square-integrable majorant. D-2 has proved the
backward generator equation, `zsr_backwardData` from a smooth kernel
family, weighted kernel composition, the first phase derivative
composition, HS and pairing estimates. The concrete generator, mixed
time derivatives, duration estimate and weighted force tail are open.
`zsr_kpBd_le` uses 400000 heartbeats locally. D-3 through D-6 remain
open. The path-norm tail bound `zsb_norm_tail` is proved.

Audit changes to the draft gate include shared representatives across time
for kernel convergence and approximation, weighted duration control,
and an explicit stopped field comparison preceding the joint CLT.
The D-4 comparison includes the supremum over both time parameters for
the product-law source remainder at fixed R and the terminal quadratic
cutoff term. For arbitrary adjoint representatives, first compare on the
f-product and transfer exceptional events by the coupling. Positivity
of f on the whole phase space would be unjustified.

## First gate ready, 2026-12-30 21:52 UTC

`zsb_family` and `zsb_corollary` compile. Both print exactly propext,
Classical.choice and Quot.sound. The family includes uniform decay of all
orders, score and derivative bounds, transport by the field of f, C¹
control of the field discrepancy and TV coupling. Row zero requires no
positivity. The corollary proves the frozen combined conclusion under
the following eight hypotheses in addition to the frozen data.

| Layer | Status and remaining input |
|---|---|
| D-1 | Open, `ZsbKernelLimit`. The change of measure for HS kernels and the uniform lifted convergence criterion, including zero pairs, are proved. Concrete convergence and spectral limits remain. |
| D-2 | Open, `ZsbBackward`. The previous operator and phase derivative reductions apply. |
| D-3 | Open, `ZsbShells`. A weighted integrated shell bound is needed. |
| D-4 | Open, `ZsbPairs`. The additional source is proved O(1/N) in product L¹ by `zsb_extra_L1`. The lower microscopic input and stopped comparison remain. |
| D-5 | Open, `ZsbCLT`. Contiguity is proved conditional on the joint limit, via the empty test list. |
| D-6 | Open, `ZsbProjection`. Projection and stopped fields remain. Removing the stop from the residual, projecting the empirical path, and transferring all three subcritical statements to f are proved. |
| Coulomb | Conditional only on `ZsbCutCoulomb`, the first conjunct of `cut_micro_mixture`. |
| Upper microscopic | Conditional only on `cut_upper_family`, its second conjunct. |

`zsb_cut_mixture` and `zsb_cut_score` supply the required Team D inputs
to these two conclusions. No additional heartbeat overrides or
counterexamples. The frozen files are unchanged.

## 22:04 orders applied, 2026-12-30 22:06 UTC

D-3 cancelled. D-4 transferred to the chief. No unpublished D-4 files or
Zsp edits. ZsbSource, ZsbCentre, ZsbRemove, ZsbLog and ZsbTransport are
available. In particular `zsb_push` transports an arbitrary row between
any two times in the profile interval.

The seven remaining named inputs of `zsb_corollary` are now
`ZsbKernelLimit` (D-1), `ZsbBackward` (D-2), `ZsbPairs` (chief),
`ZsbCLT` (D-5), `ZsbProjection` (D-6), `ZsbCutCoulomb` and
`ZsbCutSubcritical` (Team C). The latter reproduces the pending signature
of cut_upper_family without the lower bound. `ZsbRegular` is unchanged.
`ZsbPairs` takes only the backward data and the microscopic estimate.

D-1 has proved the fixed-radius generator estimates on the support, a
common majorant, absorption and measurability. The covariance modulus
of the limiting flat profile is needed to construct the scalar continuous
modification in D-5. Fixed-radius Lipschitz constants alone give no
uniform rate as R tends to zero. D-2 has priority. D-5 has proved the
finite-list CLT and measurable likelihood path. D-6 has proved the
particle projection and joint cylinder reductions and the retained
fraction limit. All four jobs remain open. No new heartbeat overrides.

## 22:12 UTC

D-6 uniform projection is proved conditional only on the joint limit.
`zst_projected_mixture` discharges the second half of `ZsbProjection`.
The stopped field estimate remains open. D-2 now has fixed-row slice
data, the weighted score derivative, smooth centring and terminal
derivative estimates. `zsr_correction_jets` uses 400000 heartbeats
locally. D-5 has reduced the path limit to a covariance modulus and the
stopped grid and modulus bounds. The seven inputs of the skeleton have
not changed.

## 22:14 UTC

D-2 `zsb_rk_smoothFamily` is proved for a general ZsbSlice and ZsbRowFrame,
including both centring identities. `zsb_slice` and `zsb_row_frame` give
these hypotheses for every positive row. The local physical derivative
estimate `zsb_phys_jet_le` separates score jets from the force bound.
`zsb_rk_family_hasFDerivAt` uses 400000 heartbeats locally. D-5 also
has the transported adjoint modulus and the centred pair moment.

## 22:18 UTC

D-2 fixed-cutoff bounds are now proved in abstract form by
`zsr_backwardData_fixed`, with explicit constants depending only on the
two jet and weight bounds and the time horizon. The mixture generator
satisfies the required uniform estimates by `zsb_gen_jets`. The local
heartbeat limits are 600000 for `zsr_fixed_jets` and 700000 for
`zsr_backwardData_fixed`. D-6 has also reduced the stopped-field part to
sweep estimates. The interface and the seven skeleton hypotheses stand.

## 22:26 UTC

D-2. `zsb_array` and `zsb_array_fixed` close the first two clauses of
`ZsbRegular` for one common choice of the array. `zsb_regular_of_small`
leaves the duration and mean estimates. No interface change.
`zsb_tail_phase` proves the weighted force tail of order R^(1+d)
and `zsb_diff_field` bounds the centring error. The pointwise backward
equation, the weighted Grönwall step and the arclength bound for the
symmetric source have compiled. Local heartbeat limits are 700000 for
`zsr_duration_gronwall` and `zsr_arclength_rpow`, 750000 for `zsr_seed`.

D-5. The tightness and limiting Gaussian grid results reduce the CLT to
`ZscCovarianceModulus` and `ZscStoppedGridPolynomial`. D-6 has the
weighted singular convolution and flat Dyson estimates. D-1 and all four
final statements remain open. The seven skeleton hypotheses stand.
Team C's main still has the threshold argument on `cut_upper_family`.

## 22:33 UTC

D-2. The weighted column bound `zsb_col` and the physical two-particle
tail estimate `zsb_tail_phys` hold uniformly in N. The generic duration
theorem `zsr_backwardData_duration` uses 600000 heartbeats locally.
D-5 now reduces to `ZscCovarianceModulus` and
`ZscPairGridApproximation`. Bounded recentered tensor transfer is proved.
D-6 has the first projection change and Dyson projection. No change of
the hypotheses of `zsb_corollary`.

## 22:36 UTC

D-2. `zsb_small` proves the mean error of order R^(2d) from duration.
The change of variables and the mean estimate use default heartbeats.
`zsr_seed_weighted` uses 700000 locally. The duration assembly is in check.
D-1. `zsb_generator_kernels` proves all the regularised-generator
clauses including the common-space convergence at zeros. The spectrum
of the limiting covariance still needs its Hilbert–Schmidt estimate.
The propagator bounds and gap now require only 0 < T and linearised data.

## 22:38 UTC — D-2 closed

`ZsbBackward.lean` provides `zsb_backward hα hf hg D` with result
`ZsbBackward D (zsbF hα hf g)`. All four clauses of `ZsbRegular` hold for
the same P. No change to the D-4 interface. Local limits 650000
(`zsr_array_duration_core`) and 500000 (`zsr_array_duration`).
The build and axiom checks passed. The named argument in the generic
skeleton can now be discharged. D-1 `zsb_spectral` gives the spectra from
HS membership, and `zsb_covariance` gives both D-5 moduli from the
two-endpoint HS estimate. D-1, D-5 and D-6 continue. D-3 cancelled,
D-4 reassigned. All four frozen statements are still conditional.

## 22:39 UTC — D-6 closed

`ZstClose.lean` supplies `zst_projection_mixture`, including the stopped
field and uniform TV projection, for the genuine family. The latter
uses exactly the joint-limit premise in the interface. No new heartbeat
overrides. The skeleton arguments for D-2 and D-6 can both be filled.
D-5 is working on finite tensor approximation. D-1 is working on fixed-R
propagator comparison and the limiting flat profile's HS time modulus.

## 22:44 UTC

D-1. `zskDensityEmbedding`, its adjoint and the lifted operator and
propagator identities handle the zero set without division by a
positive lower bound. `zst_loss_shells` controls the time-integrated
force on arbitrary intervals for the limiting flat f. The local
heartbeat limits are 650000 in ZstLossVisits, and 300000, 500000,
350000, 350000 in ZstLossShells. `zsb_primitive_bound` lifts such a
bound to a weighted Hilbert–Schmidt estimate. D-5 spectral approximation
is compiled. D-2 and D-6 stay closed.

## 22:46 UTC

D-5 conditional on D-1. `zsc_canonical_clt` compiles with two analytic
inputs, the flat covariance modulus and a witness of `ZscReferenceLimit`
for the same array (including measurable HS reference representatives).
There is no further stochastic grid hypothesis. Local limit 600000 in
`ZscCanonicalPairs`. D-1 `zsb_defect_ordered` derives the full two-time
covariance bound from an HS estimate on the integrated generator.

## 22:47 UTC — limiting covariance proved

`zsb_flat_hs`, `zsb_flat_covariance` and `zsb_kernels` now compile for
1 < α < 2. This discharges the covariance and spectral hypotheses for
the original f, including at zeros. D-5 needs only the reference kernel
comparison from D-1. Remaining D-1 work is regularised propagation,
its scalar traces and removing the cutoff.

## 22:56 UTC — convergence estimates

D-1 `zsk_fixedR_backward_converges` gives the lifted L² limit uniformly
in both times. `zsb_cutoff_trace` gives the full last clause of
`ZsbKernelLimit` for any reference family with bounded continuous generators,
via the HS rate C(2R)^(β−α) for α < β < 2. D-5 `zsc_trace_row_bounds`,
`zsc_trace_fixedR` and `zsc_trace_fixedR_modulus` give the needed fixed-R
estimates. We are constructing a measurable centred reference evolution
for f to instantiate these results. No changes to `ZsbRegular`.

## 2026-12-31 00:08 UTC — corollary reduced, sign work started

Proof head 3846a6037, accepted on main per 23:39 orders. The report
update at 23:05 was interrupted by an execution environment reset.
All 195 ZeroSub modules built. The audit covered 497 theorems and lemmas
including private helpers, with only propext, Classical.choice and
Quot.sound. No new heartbeat overrides. No contradiction of the TeX.

| Job | Status | Result |
|---|---|---|
| D-1 | Closed | `zsb_kernel_limit` for 1 < α < 2, including fixed-R scalar convergence through T+1 and a common reference evolution |
| D-2 | Closed | `zsb_backward`, unchanged `ZsbRegular` |
| D-3 | Cancelled | No shell input |
| D-4 | Chief's writers | `ZsbPairs`, stopped approximation given the backward and microscopic hypotheses |
| D-5 | Closed | `zsb_clt` with all reference and covariance inputs proved |
| D-6 | Closed | `zst_projection_mixture`, stopped field and projection implication |
| TV, mutual contiguity, process | Conditional | `ZsbPairs` and `ZsbCutSubcritical` |
| Overlap | Conditional | `ZsbCutCoulomb` |

`ZsbConclusion` gives the four separate results. `ZsbFinal.zsb_corollary_reduced`
(file ZsbFinal, namespace RieszChaos.ProofsB) supplies four of the seven
hypotheses of `zsb_corollary`. Only `ZsbPairs`, `ZsbCutCoulomb` and
`ZsbCutSubcritical` remain. The last now matches the wider
`cut_upper_family` on main. The chief will integrate the frozen files.
Note that ZerRed currently imports Variants.ZeroDensity directly.

Following the 23:39 and 23:47 orders, copied the planned definitions
into SgqDefs and SgwDefs. Both compile. S-1 and both parts of S-2
are active. S-3 to S-5 follow in rotation. G1–G4 and Q6 are reserved
for the chief. The fine row has only N^(-κ) to spare, so κ′ must
be smaller than κ.

## 00:21 UTC — first analytic interfaces

S-1 `sge_block_edge` gives the block row bound N^(-(κ−κ′)/2)
for 0 < κ′ < κ on the good event. Neighbourhood transfer remains.
S-2 has the scaled independent seed, ordered directional chain rule,
time integration, G1–G4 conditional update and restricted neighbour sum.
S-3 `sge_data` produces the entire `SgqData` structure conditional on
Q6, weights, diagonal and off-diagonal estimates, and directional bounds
for endpoints, density and log determinant. The first interpolation lemma
is `sge_chain_point`. S-4 has started. S-5 is queued in rotation.
Local heartbeat settings in SgeStepInputs and SgeStepUpdate are 600000
and 700000 respectively. No change to the shared definitions.

### 00:27 UTC — S-2 shared statement

For the two consumers S-3 and S-4 the precise target is `SgePathTarget D` in `SgePathTarget.lean` (build pending). For r ≤ 64, J,n fixed, m ≥ m₀(r,J,n), sufficiently small κ,δ₀,δ in that order and all large N, each left or right scaled endpoint path P = `sgeMarkPath n p e k` is smooth on sgmU and
‖∂ₐ P(x)‖ ≤ C · (1 if all aᵢ are in e, else N^(-κ/2)) · sgmW κ m p ({e} ∪ labels(a)) x
for 1 ≤ |a| ≤ J. C and N₀ precede p,e,k,x and a. Use J=M+1 for the matrix, higher J for interpolation. The underlying induction uses κ/2. This remains a target. One force update with the actual scales, the S5 integral limit, the symbol composition estimate and the mixed interpolation inequality are proved. Local maxHeartbeats 400000 in SgePathCompare and 790000 in SgeDetIntegral and SgeDetLimit. Merged the canonical definitions from main. S-5 stopped.

Closed and audited: the independent path at each mark, derivative bounds under the two time integrals, summation over neighbour contributions, and the full single regularized force update for each of the coarse, fine and tested steps. The single update assumes the time jets needed to differentiate under the integral and the relative-path closeness needed for the uniform comparison with the independent force majorant. `SgePathCompare` uses a local 400000 heartbeat budget. The actual coordinate recursion, iteration of the constants and graph budgets, and the passage to contracted weights in the target remain open.

### 00:33 UTC — uniformity in the regularised force estimates

Both S-2 and S-3 need a constant chosen before N and the radius l. In S5/ForceDeriv the current `scaledPredictionQ_iteratedFDeriv_bound` and `WBu_predictionQ_uniform` choose it after N and l. These statements are true but do not give the required uniformity. I am extracting the uniform constants from the proofs, in new SgeForce files. No change requested to the shared statements. The direct positive-order Jacobian criterion with Q6, the two orientations of contracted links, the hull product and lower bounds, and the elementary scale bounds are now proved.
S-4 retained per the 00:30 assignment. Target names sge_nbhd, sge_data_target and sge_factor_target.

### 00:40 UTC — uniform force constants closed

`SgeForceUniform.sge_force_uniform` is proved and audited. It has exactly the bound of `scaledPredictionQ_iteratedFDeriv_bound`, now with ∀ k ≥ 1, ∃ C ≥ 0, ∀ N ≥ 1, ∀ 0 < l ≤ h, ∀ p. This resolves the uniformity issue for both consumers. The proof follows the S5 chain from the radial and velocity scalar derivatives through the weighted cutoff and exterior estimates. No raised heartbeats. The path iteration with supplied time jets and comparison bounds is proved in `SgePathIteration`. The determinant rate under the geometric and limit hypotheses, the 3/2 majorant comparison and the mark-bracket transfer are proved.

### 00:44 UTC — S-1 and S-2 progress

The scaled flow bound, nearby weight comparison, sharp 3/2 H comparison, pairwise force variation and SgcPath order-one derivative package are checked. SgeWeightForce uses a local maxHeartbeats 400000. S-2 now has the scaled background and tested update identities and geometric comparisons for every update. The shared force cap `sge_force_input` uses a single sequence valid for all truncation orders.

### 00:45 UTC — S-1 stability closed

`sge_good_row_near` transfers all clauses of PredictionGoodRow from constant 1/2 to 1 for a fixed scaled radius, uniformly in N, on SgcPath. The remaining S-1 assembly into `sgm_nbhd` is written, awaiting the cold SgmInputs build. Also checked the compact-range log-determinant estimate, SgcPath first-derivative induction and geometric tail bound.

The S5 uniform iterate derivative estimate and both path and Jacobian recurrences now compile. Local maxHeartbeats 500000 and 790000 in SgeDetLocal, 790000 in SgeDetJacStep, 500000 in SgeDetPathStep.

### 00:47 UTC — determinant and symbol

`sge_det_good_limit` gives the actual local S5 limit and tail under the uniform order-two force cap, which is supplied by `sge_force_input`. SgeDetContract and SgeDetGood each use local maxHeartbeats 790000. `sge_log_jet_cap` transfers entry bounds to all positive log determinant jets through a chosen order on the compact diagonal range. Uniform score and polynomial margin lemmas for S-4 also compile.

### 00:55 UTC — generic data assembly

`SgeEndpointCap.package` now compiles with standard axioms. Positive derivative bounds through 3(M+1)+1, the off-block gain, the N^-1000 diagonal error, and the graph lower bounds on the doubled neighbourhood yield the SgqData conclusion on its interior once the density jets are supplied. In particular the small log volume is proved, via interpolation with step N^(-500/k) for order k. The threshold for Q6 is chosen before shrinking the parameter family. D-6's blockwise log-density and scaling estimates are checked. Remaining work is the full path estimate, trial instantiation, and S-4.

### 00:56 UTC — S-2 at fixed configuration

The actual full-label derivative estimate `sge_path_at` and smoothness of the tested paths in all scaled marks are proved. The contracted graph fiber has cardinality ≤ 2^((6m)^2), independently of N. The final steps are the uniform choice of thresholds, pointwise contraction and change of mark coordinates. The common Sgm build is still warming Cut dependencies.
The 00:55 mixture hint agrees with the estimate used here, via ZsbLog on the exact mixture. For the good-row passage the 3/2 comparison in SgeWeightMajorant suffices.

SgeCollapseSum proves the connected-graph sum comparison, local maxHeartbeats 500000.

### 01:01 UTC — uniform label estimate and recheck

`sge_path_trial_all` is proved for all orders through J and all n, including n = 0, with constants preceding N. SgeCollapse and SgeCollapseHull give the κ/2 to κ comparison with the gain when at least two blocks occur. The 123 Sge modules preceding SgePathTrial were rebuilt together on the merged definitions. All 233 axiom printouts (including definitions) contain only propext, Classical.choice, Quot.sound. The concrete trial wrappers still await their cold Cut closure.

### 01:04 UTC — audit

The independent review found no quantifier or zero-set obstruction in the concrete statements. Mixed derivatives retain the extra N^(-κ/2). The log estimate uses the positive mixture, and the symbol scaling estimate sge_factor_scale is checked.

### 01:11 UTC — trial determinant and weights

The Sgm coordinate map and its path derivatives, sge_mark_endpoint, and the equality sge_contract on all contracted edges are checked. SgeDetFinal gives sge_det_neighbourhood_rate_trial (the N^-1000 error) and sge_det_margin_trial for all trials with the good row and differentiable endpoint on the doubled neighbourhood. SgeDetMargin uses local maxHeartbeats 790000.

### 01:11 UTC — I1 closed

Import RieszChaos.ProofsB.SignCore.SgeNbhd for sge_nbhd (D : CutTrial) : sgm_nbhd D. No extra hypothesis. The weight upper and lower bounds and the symbol scaling for trial paths also compile.

### 01:12 UTC — S-2 closed

Import RieszChaos.ProofsB.SignCore.SgePathFinal for sge_path_target (D : CutTrial) : SgePathTarget D. No extra hypothesis. The definition SgePathTarget is in the module of the same name. For each r ≤ 64, derivative cutoff J and iteration count n, m₀ precedes κ, the mark exponents, neighbourhood, N₀ and C. All later predictions use those same constants. Both tested labels are covered. Any mixed derivative involving another block gains N^(-κ/2). The S-4 assembly sge_factor_of_bounds now needs only symbol estimates after applying sge_path_target and sge_nbhd.

### 01:15 UTC — dependency check for S-3 and S-4

SgeDensity, SgeDataTarget (sge_data_of_path) and SgeSymbolLocal compile. The remaining common estimates concern log F_N and its symbol. I found a prospective import cycle if we import ZsbLog to prove them, since ZsbDefs reaches ZeroDensityDefs, TheoremMain and Estimates.Micro. We are applying the same argument directly at time zero and transporting by D.clamped, using SgePathCharacteristic. No change to the interfaces. SgmInputs and CutMicroRows already depend transitively on Estimates.Sign, so keep the statement import split in mind for final assembly.

### 01:17 UTC — mixture derivatives

sge_mix_initial gives positivity, smoothness and relative jets of every order with cost N^κ at time zero, including N=1. sge_mix_transport proves the identity D.F N t = D.F N 0 ∘ D.flow.Φ 0 t using the Vlasov equation within the closed interval. Both use only CutMicroRows and Mathlib. No assumption on g at the zeros. For the chief's eventual Sign split the existing shortest chain is CutMicroRows → TwoVisitSwitch → SwiCut → SwiMin → Estimates.Sign. SwiMin appears to use only the definitions.

### 01:18 UTC — I2 closed

Import RieszChaos.ProofsB.SignCore.SgeDataFinal for sge_data_target (D : CutTrial) : sgm_data D. There are no additional hypotheses. The initial relative bound, relative_partition_log_N from VarSup.PicardAffine and the characteristic jet estimates give sge_factor_trial_log in all regimes. We use this bound for sgmL on the varied marks. The endpoint criterion uses S-2 on a doubled neighbourhood. No Estimates.Micro import is needed.

## 2026-12-31 01:19 UTC — Team D analytic inputs complete

Import `RieszChaos.ProofsB.SignCore.SgeFinal`. In namespace `RieszChaos.ProofsB` the exact results for any `D : CutTrial` are

```lean
sge_nbhd D          : sgm_nbhd D
sge_path_target D   : SgePathTarget D
sge_data_target D   : sgm_data D
sge_factor_target D : sgm_factor D
sge_trial_inputs D  : sgm_nbhd D ∧ sgm_data D ∧ sgm_factor D
```

No auxiliary hypotheses remain on these theorems. All 162 Sge modules built together (20318 jobs). All 298 theorems and lemmas, including private ones, have matching axiom checks. All 309 printouts, including repeat checks and definitions, give only propext, Classical.choice and Quot.sound. No TeX contradiction found. The final import closure avoids Estimates.Micro and the headline Main theorems. The only direct import of Estimates.Sign in the closure is the existing SwiMin file as noted above.

| Job | Status | Result or remaining input |
|---|---|---|
| D-1 | Closed | zsb_kernel_limit |
| D-2 | Closed | zsb_backward |
| D-3 | Cancelled by chief | No shell hypothesis |
| D-4 | Assigned to the chief | ZsbPairs |
| D-5 | Closed | zsb_clt |
| D-6 | Closed | zst_projection_mixture |
| TV, contiguity, empirical process | Conditional | ZsbPairs and ZsbCutSubcritical |
| Overlap | Conditional | ZsbCutCoulomb |
| S-1 | Closed | sge_nbhd |
| S-2 | Closed | sge_path_target |
| S-3 | Closed | sge_data_target |
| S-4 | Closed | sge_factor_target |
| S-5 | Closed by chief | sgq_cutoff |

The generic zsb_corollary takes ZsbKernelLimit, ZsbBackward, ZsbPairs, ZsbCLT, ZsbProjection, ZsbCutCoulomb and ZsbCutSubcritical. In zsb_corollary_reduced only ZsbPairs (chief), ZsbCutCoulomb and ZsbCutSubcritical (Team C) remain. The chief reserves the final frozen applications. The good-event input sgm_bad is assigned to Team E and the final signed assembly to the chief. No open Team D lemma remains under the 00:55 orders.

Complete local maxHeartbeats inventory for Sge files, all scoped with in

- 400000 in SgePathCompare and SgeWeightForce
- 500000 in SgeCollapseSum, SgeDetLocal and SgeDetPathStep
- 600000 in SgeStepInputs
- 700000 in SgeStepUpdate
- 790000 in SgeDetContract, SgeDetGood, SgeDetIntegral, SgeDetJacStep, SgeDetLimit, SgeDetLocal and SgeDetMargin
