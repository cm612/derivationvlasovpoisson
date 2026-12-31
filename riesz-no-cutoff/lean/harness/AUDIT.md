# Gate 2a statement and proof-status audit

## Scope and provenance

Source: `riesz-no-cutoff/Coulomb-subcritical-rev1.tex` and the Lean declarations in this R5 worktree, after merging `main` at `d46c253` and applying R3-fix 1–2 and R4-fix 1–2. B02 (`remark_timeShift`) is included. B12–B19 were not started.

**Independence status.** This is a coordinator synthesis, not a completed independent final audit. Fresh auditors who wrote none of the B01–B11 statements were started and produced independent probes, but their final reports were stopped before completion when Ultramath was turned off. Their artifacts are cited below; no self-review is called independent. A fresh final auditor remains an OPEN Gate 2a requirement.

Independent evidence used:

- B01/B04: `.ultramath/smy0oa9kc/m1/AuditProbes.lean` and `probes_output.txt`.
- B03/B11: `.ultramath/smy0oa9kc/m2/probe_objects.lean`, `probe_edges.lean`, and `probe_axioms.lean`.
- B08–B10: `.ultramath/smy0oa9kc/m4/ProbeB08B09B10.lean`, `probe_B08_B09_B10.out`, and `mid_arithmetic.out`.
- N=0/N=1: `.ultramath/smy0oa9kc/m5/probes/AuditProbes.lean` and `AxiomDeps.lean`.
- Integral scan: `.ultramath/smy0oa9kc/m6/scan_RieszChaos_fresh.out`, independently rerun in this worktree.
- B02: `.ultramath/smy0ocgua/m2/CheckB02.lean` and `check.out`, written by the auditor rather than the statement implementer.

Proof status is separate from source fidelity. `PROVED` below means an axiom audit exactly `[propext, Classical.choice, Quot.sound]`; `OPEN` means the declaration still has `sorryAx` or depends on an open component. A clean axiom list does not establish TeX fidelity.

## 1. Statement-by-statement source map

| Item | TeX | Lean declaration(s) | Differences and proof status |
|---|---|---|---|
| B01 `theo:main` | 140–156 | `theorem_main`, `theorem_main_hilbertSchmidt`, `theorem_main_tv`, `theorem_main_dichotomy`, `theorem_main_contiguity`, `mainTVSupremum` | Universal `D` and `B`; covariance is on the actual `centredL2`. The real supremum uses `1 ≤ k ≤ N`, so `N=0` is empty and returns 0; `mainTVSupremum_zero` and `mainTVSupremum_bddAbove` are PROVED. Component analytic theorems are OPEN. |
| B02 Remark 2 | 158–166 | `remark_timeShift`, `remark_timeShift_tv`, `remark_timeShift_contiguity`, `remark_timeShift_necessity`, `remark_timeShift_necessity_uniform`, `remark_gaussianWellDefined` | Shifted laws use independent sampling from `f_s` and `U_{t,s}` on `L²(f_0)`. Gaussian well-definedness needs only finite-Schur propagator data and no HS/strong assumption. Uniform necessity is stated for every sequence of time pairs with `δ ≤ t_N-s_N`; constant sequences recover a fixed pair and `δ>T` is contradictory. The former empty-domain supremum was removed. The four analytic assertions are OPEN. |
| B03 `theo:process` | 168–209 | `theorem_process`, `processJointPath`, `processResidualValue`, `AdjointRepresentative` | Full `L²` is used with zero-average tests because `A_t` kills constants and adjoint tests are centred. A zero continuous default occurs only on the null collision set. `ψ` is jointly continuous and bounded rather than an arbitrary time-dependent `L²` representative. `D,W,res,L,ψ` are universal; spectral resolutions are separate from `LinearisedData`. Path/collision support is PROVED; the headline and continuous-model/adjoint existence nodes are OPEN. |
| B04 `theo:overlap` | 225–233 | `theorem_overlap`, `overlapError` | Statement structure, initial product law, Riesz particle flow off collisions, `ω=19/400`, `ε>0`, and time ordering agree with the source. The analytic theorem is OPEN. |
| B05 `lem:micro` | 396–417, 1997–2016 | `lemma_micro_subcritical`, `lemma_micro_coulomb`, `lemma_micro_symbol`, `UniformPolynomialSymbolBounds` | Uses `C¹`, not unnecessary joint `C∞`; the post-`T` cutoff is documented. Symbol and every phase derivative are jointly continuous. Locality is only `r ∈ [0,s]`, with explicit collision-free residual equality. Suprema are in `ℝ≥0∞` and integrability is explicit. All three estimates are OPEN. |
| B06 `lem:schatten` | 475–482 | `lemma_schatten`, `schattenAdjointRemainder`, `schattenCovarianceRemainder` | Universal `LinearisedPropagatorData`; no spectral/HS field is bundled at Coulomb. Finite-Schur and fixed-frame centring fields are delivered by the separate propagator-existence node. The estimate is OPEN. |
| B07 `lem:backward` | 496–562 | `lemma_backward`, `lemma_backward_operator`, `lemma_backward_traceLog`, `lemma_backward_error`, `RegularisedBackwardData` | `Pkernel` is jointly continuous, phase-`C¹`, bounded with bounded phase derivatives, differentiable in `s`, symmetric and separately centred. Terminal-supremum errors use `ℝ≥0∞`. The exact residual and terminal condition are PROVED; analytic nodes are OPEN. |
| B08 `lem:mid` | 947–1028, 1042–1044, 1145–1152, 1195–1225 | `lemma_mid`, `ShellMidScaleData`, `UniformShellTimeStarBound`, `shellMidScaleDataSubcritical`, `shellMidScaleDataCoulomb` | Compact shell generalisation is required for dyadic summation; fixed power is the singleton case. Constants and thresholds are ordered `eventually N, ∀ z ∈ K`. Correction smallness has independent `η`, not `scData.delta`. A single polynomial lower bound covers all seven lengths uniformly. Explicit affine tables and 16 uniform bounds are PROVED; the estimate is OPEN. |
| B09 `lem:sign` | 1290–1326, 1499–1514, 1707–1819 | `lemma_sign`, `predictionQ`, `backgroundPath`, `testedPath`, `predictedPath`, `signProduct` | Explicit curl/integral recursion replaces `PredictionData`. The update threshold `n₀≥3` and analytic particle threshold `N₁` are independent. Integrability is only after `N₁`; `KΘ,NΘ` encode multiplier bounds and `C` is chosen before blocks/time/offsets. Initial value, measurability, omission and block-family existence are PROVED; the estimate and strong-profile measurable-flow existence are OPEN. |
| B10 `rem:limits` | 2018–2035 | `remark_limits_subcritical`, `remark_limits_coulomb` | No mathematical difference found. Both arithmetic theorems are PROVED and accepted. |
| B11 `cor:zero` | 2045–2061 | `corollary_zero`, `corollary_zero_subcritical`, `corollary_zero_process`, `corollary_zero_overlap`, `FlatProfile` | Strict positivity/log regularity and likelihood are removed, not hidden. The empirical path shares the collision-safe field component. `D,B,W,L,ψ` are universal; `exists_adjointRepresentative_flat` supplies the matching flat-profile node. TV suprema have `BddAbove` proofs. Component corollaries and existence nodes are OPEN. |

## 2. Headline object / existence node / hypotheses

`exists_rieszParticleFlow α hα N` supplies every particle-flow input. `exists_isonormalData` is proved. `exists_linearisedData` has no separate proof hole but still depends on `exists_linearisedPropagatorData`.

| Headline | Object | Existence node and exact hypotheses; implication check |
|---|---|---|
| B01 | `S` | `exists_rieszParticleFlow α (isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax) N`: headline range suffices. |
| B01/B02 | `D` | `exists_linearisedData hα1 hαmax hbase hstrong`: exactly the B01/B02 hypotheses; propagator existence remains OPEN. |
| B01/B02 | `B` | `exists_countableCentredBasis hbase`: exactly the base profile; PROVED. |
| B02 Gaussian | `P` | `exists_linearisedPropagatorData ⟨hα1, hα2.trans_lt (by norm_num)⟩ hbase`: covers the full `1<α<2` Gaussian range; OPEN. |
| B03 | `D` | Same B01 node with the same conditional strong-profile hypotheses. |
| B03 | `W` | `exists_isonormalData (Lp ℝ 2 (vlasovMeasure f 0))`: no profile hypothesis; PROVED. |
| B03 | `res` | `exists_A_t_spectralResolution hα1 hαmax hbase hstrong D ht`: exact headline hypotheses and `t∈[0,T+1]`; OPEN through the covariance-defect node. |
| B03 | `L` | `exists_continuousLimitModel hα1 hαmax hbase hstrong D W res φ`: exact headline hypotheses; OPEN. |
| B03 | `ψ` | `exists_adjointRepresentative hα1 hαmax hbase hstrong D φ`: exact headline hypotheses; OPEN. |
| B04 | `S` | `exists_rieszParticleFlow 2 ⟨by norm_num, by norm_num⟩ N`: the Coulomb headline is covered; flow construction OPEN. |
| B05 | `S`, cutoff | `exists_rieszParticleFlow`; `exists_smoothCutoff`: the stated `χ` inputs are covered; flow OPEN, cutoff PROVED. |
| B06 | `D` | `exists_linearisedPropagatorData ⟨hα1, hα2.trans_lt (by norm_num)⟩ hbase`: exact B06 range; OPEN. |
| B07 | `D` | `exists_regularisedBackwardData ⟨hα1, hα2.trans_lt (by norm_num)⟩ hbase hχ hR`: exact B07 inputs; OPEN. |
| B08 | `scData` | `shellMidScaleDataSubcritical` and `shellMidScaleDataCoulomb`: explicit compact intervals, all relations and uniform lower bounds PROVED. |
| B09 | `flow` | `exists_independentVlasovFlow hα hf`: exact `lemma_sign` profile/exponent hypotheses; OPEN. |
| B09 | blocks | `exists_signBlocksAt`, `exists_signBlocksFamily`, `exists_signBlocksTriplesFamily`: fixed-count large-`N` inhabitance PROVED; fixed-`N` validity is separately required after `N₁`. |
| B11 | `D` | `exists_linearisedData_zero hα1 hαmax hf`: exact flat-profile hypotheses; OPEN. |
| B11 | `B` | `exists_countableCentredBasis_zero hf`: exact flat-profile hypothesis; OPEN. |
| B11 | `W` | `exists_isonormalData`: no profile hypothesis; PROVED. |
| B11 | `L` | `exists_zeroEmpiricalLimitModel D W φ`: inputs occur in the corollary; OPEN. |
| B11 | `ψ` | `exists_adjointRepresentative_flat hα1 hαmax hf D φ`: exact flat-profile corollary hypotheses; OPEN. |

## 3. N=0 / N=1 audit of every source module

| Module | Result |
|---|---|
| `Basic` | No particle-count statement; pass. |
| `Setting/Prelude` | `collisionSet 0` and `collisionSet 1` are empty because distinct labels are required. Cutoff and zero-kernel witnesses remain valid; pass. |
| `Setting/Profile` | No particle-count premise. Profile existence is deliberately restricted to `1<α≤2`; no `N=0/1` issue. |
| `Setting/ParticleFlow` | Collision-free configurations are vacuously allowed at `N=0/1`; flow existence is a separate OPEN node, not a hidden hypothesis. |
| `Setting/Measures` | `Config 0` is a singleton function type; `k≤N` is enforced for marginals. Product/marginal probability instances were checked. |
| `Setting/Linearised` | No particle-count premise. Schur constants are finite `ℝ≥0`; the counting-measure non-example remains compiled. |
| `Setting/Empirical` | `secondMoment_pairKernelAverage` explicitly requires `1≤N`; no claim at `N=0`. |
| `Setting/Linearised` propagator layer | Identity/composition/inverse and uniqueness are independent of `N`; no degenerate-index hypothesis. |
| `Infra/CentredL2` | Zero class and zero-average witnesses exist; finite-measure assumptions are explicit. |
| `Infra/Gaussian` | Empty finite coordinate sets are allowed; identity/zero covariance witnesses are PROVED. |
| `Infra/Isonormal` | No particle-count issue; existence is PROVED. |
| `Infra/Schatten` | Basis indices may be empty; zero/rank-one cases and basis independence are PROVED. |
| `Infra/TraceLog` | Zero resolution and empty-spectrum conventions are explicit; existence and independence are PROVED. |
| `Infra/SecondChaos` | Finite partial sums may be empty; existence and resolution uniqueness are PROVED. |
| `Infra/TV` | TV distances are in `[0,1]` under probability instances; `tvDistPaper_le_one` is PROVED. |
| `Infra/Asymptotics` | `lengthScale` conventions at `N=0` are not used to prove fixed-small-`N` claims; all smallness is eventual. |
| `Main/ProcessData` | Initial product law is a probability for every `N`; zero test is a valid `ProcessTest`. |
| `Main/FieldPath` | Empty collision sets at `N=0/1` cause no default-path discontinuity; null-collision proof is PROVED. |
| `Main/TheoremProcess` | `Fin m` test lists include `m=0`; product measures remain probabilities at `N=0/1`. Headline remains OPEN. |
| `Main/Covariance` | `k/N` is zero at `N=0` because `k≤0` forces `k=0`; scaled covariance positivity is PROVED for both `N=0` and `N=1`. |
| `Main/TheoremMain` | Empty `N=0` supremum is zero and every shifted TV range is bounded. Uniform necessity uses sequences rather than a possibly empty gap-domain supremum. Analytic nodes remain OPEN. |
| `Main/TheoremOverlap` | No `k`-index or `1≤k` premise; particle/product probabilities cover `N=0/1`. |
| `Estimates/Micro` | `ℝ≥0∞` suprema avoid real-unbounded totalisation; no false all-`N` premise found. |
| `Estimates/Schatten` | No particle-count premise; no issue. |
| `Estimates/Backward` | No small-`N` premise; `ℝ≥0∞` terminal suprema avoid totalisation. |
| `Estimates/Mid` | All relations are eventual and uniform over `z`; no fixed `N=0/1` conclusion. The new lower bound is also eventual. |
| `Estimates/Sign` | `SignBlock 0` and `SignBlock 1` are empty and compiled non-examples. The fixed-`N` statement requires integrability only after `N₁`, with validity at that same `N`. Early-`N` multiplier counterexample compiles. |
| `Estimates/LimitsRemark` | Arithmetic only; both declarations PROVED. |
| `Variants/ZeroDensity` | `N=0` TV supremum is empty and bounded; flat-profile basis and adjoint existence remain explicit OPEN nodes rather than hidden assumptions. |

The compiled regression file `harness/blueprint/SignCounterexamples.lean` additionally checks `SignBlock 2`, thresholded families, and the explicit prediction at `N=1`.

## 4. Ordered pattern searches

### R3-fix patterns

- Same exponent in hypothesis and conclusion: the only hit was `lemma_mid`'s former `UniformLittlePowerWith K scData.delta B 1`. It is now `∃ η > 0, UniformLittlePowerWith K η B 1`. No remaining use of `scData.delta` occurs in a conclusion.
- Power scale only pointwise in a parameter: the only hit was `ShellMidScaleData.r_power,…,nu_power`. `uniform_power_lower` now supplies one `C` and `eventually N, ∀ z∈K` for all seven lengths; both explicit witnesses use `C=1`. No other compact-parameter power-scale statement was found.

### R4-fix patterns in micro, backward, mid, main, and variants

- Eventual hypothesis but conclusion for every `N`: the former `lemma_sign` was the only headline hit. It now fixes `N` and requires validity/integrability only after `N₁`. `SignBlocksValidFrom` remains solely as a non-vacuity helper and is not used by the headline.
- Constant chosen after an object over which the application takes a supremum: the former block-family quantification was the hit. `KΘ,NΘ` are now supplied before `C,N₁`, and blocks, `s`, and `u` come after `C,N₁`. `UniformShellTimeStarBound` already places `C` and the eventual threshold before `z` and `s`. No additional headline instance was found.

## 5. Integral scan

Command: `lake env lean .scratch/ScanIntegrals.lean`, using `vpfp-no-cutoff/lean/harness/scripts/scan_integrals.lean.txt` on `RieszChaos`.

Final B02-inclusive result: **1714 declarations scanned, 3 suspicious hits**.

| Declaration | Verdict |
|---|---|
| `RieszChaos.Infra.SecondChaos.RieszChaos.integral_sq_sub_one` | SAFE: the integrand is intentionally `(W a)^2-1` under a probability measure. The proof supplies `MemLp.integrable_sq` and `integrable_const` before using `integral_sub`. |
| `RieszChaos.Estimates.Sign.RieszChaos.integralUpdate` | SAFE: the initial `velocity z0` is intentionally integrated over the finite interval `[0,u]`; it is the `X'=V` update, not a constant added accidentally to an infinite-measure integral. |
| `RieszChaos.Estimates.Sign.RieszChaos.integralUpdate.eq_1` | SAFE: generated equation of the same definition, same verdict. |

No direct `CoulombCutoff.Short` or `CoulombCutoff.Long` import occurs. No scan hit required a statement edit.

## 6. Build and remaining obligations

The full root build and focused axiom audits are reported with the R5 commit. The 49 direct open nodes are intentional Phase-2 analytic/existence nodes and are not claimed as proved. In particular, B02 adds four analytic nodes; B03/B11 process existence, B05–B09 estimates, B09 measurable flow, and flat-profile existence remain open.

**Gate 2a is not yet a completed independent audit.** The source/statement, N=0/N=1, existence, pattern, and integral checks are assembled above, but a fresh final auditor must review this document and the exact declarations. No B12 work may start before that review and Gate 2a approval.

## Correction 2026-12-24: `exactCoulombSecondIntegral`

The kernels of the second integral are the physical ones at the time `s` (`bKernel (linearisedKernel 2 f) s - bKernel (regularisedLinearisedKernel …) s`), evaluated at the physical configuration `D.S N s Z`. Before, the kernels pulled back by the Vlasov flow were evaluated there, so that the change of frame was applied twice. Found by Team B, corrected by the orchestrator in `Soft/ExactCoulombDefs.lean`. The text is unchanged and correct.

## State on 2026-12-31

The sections above describe the skeleton. No node is open any more: `scripts/audit.sh` passes. The differences from the manuscript are listed in `README.md`.
