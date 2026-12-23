# Phase 1 plan — Riesz propagation of chaos

**Status:** Phase 1 plan for Gate 1; no mathematical result is proved yet.

**Source of truth:** `riesz-no-cutoff/Coulomb-subcritical-rev1.tex`, revision
1 of 12 December 2026, read in full. Line numbers below are one-based TeX
source lines, not PDF lines. The shared theorem counter gives 19 numbered
environments: 6 theorems, 7 lemmas, 3 corollaries, 1 proposition and 2 remarks.
The unlabelled remark after `theo:main` is Remark 2.

**Source map:** Introduction 59–365; `sec:comparison` 366–826;
`sec:shells` 827–1270, with `sec:shortproof` at 896–944 and `sec:mid` at
987–1270; `sec:prediction` 1271–2036; `sec:zeros` 2037–2271, with
`sec:maxwell` at 2154–2233 and `sec:width` at 2235–2271; `sec:loss`
2272–2471; `sec:information` 2472–2985; `sec:soft` 2986–3396, followed by
the bibliography.

## 1. Standing formalisation decisions and checks

* Package `riesz_chaos`, library and namespace `RieszChaos`; toolchain
  `leanprover/lean4:v4.37.0`; Mathlib input revision `v4.37.0`, manifest
  revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (Part A's pin).
  Dependency resolution is bootstrap-only; no later `lake update`.
* Only Mathlib and the local `coulomb_cutoff` dependency are allowed. Import
  candidates are restricted to `CoulombCutoff.Setting` and
  `CoulombCutoff.Infra`; do not use results of `Short` or `Long` directly.
  By the Gate 1 orders, `Infra/Fluct/{HilbertCLT,IidCLT,GaussianProcess,Sobolev}`
  may be imported even though their dependency chain reaches the now-frozen
  `Short`. Every candidate name must be elaborated against the package-local
  pin during Phase 2. Names below are source-located planning candidates, not
  yet claims that the final statements elaborate.
* `RieszChaos.Setting.Prelude`: `Pos = EuclideanSpace ℝ (Fin 3)`,
  `Phase = Pos × Pos`, configurations, `α : ℝ`, and
  `rieszKernel α x = x / ‖x‖^(1+α)` away from zero, with the explicit total
  junk value `rieszKernel α 0 = 0`. Do not reuse Part A's Coulomb kernel or
  datum except for genuinely generic declarations. Potential, force,
  regularisations and collision sets are Part B definitions (TeX 73–100).
* `RieszChaos.Setting.Profile`: formalise `eq:base` (107–114) using a classical
  positive Vlasov solution on `[0,T+1]`, uniform Schwartz seminorms, bounded
  Lipschitz field and velocity score; `eq:strong` (117–120) is the full family
  of positive-order phase derivatives of `log f`, not merely first derivatives.
* `RieszChaos.Infra.TV`: the paper's `TV = sup_A |P(A)-Q(A)|` (132) is half of
  Mathlib's `MeasureTheory.tvDist` on probability measures (Mathlib's is in
  `[0,2]`). Use an explicit `tvDistPaper = tvDist / 2`, with finite/probability
  hypotheses exposed to avoid junk values.
* All asymptotic assertions are statements along `N → atTop`, with `k_N`,
  `t_N`, etc. as sequences where needed. Expand `≲`, `≲_ε`, `≲_*`, `≪`, `O_*`
  into explicit constants/filter bounds and preserve the dependencies stated
  at 358–364 and 949–955. Exact decimals in exponent tables are rationals.
* Define `P_N^R` and `P_N` as functions of time and the full configuration;
  their regularity, symmetry and centring must be sufficient for `D_N`.
  Keep the two parts and the general-symbol assertion of `lem:micro` separate.
* Every `.lean` file will be a module with a module docstring; every
  declaration cites its TeX label and line range. `autoImplicit = false` and
  `relaxedAutoImplicit = false`. Standard axioms only. Phase 2 statements use
  `sorry` deliberately; a result is proved only when its axiom audit excludes
  `sorryAx`.

## 2. Module layout and dependency order

| Module | Contents |
|---|---|
| `RieszChaos/Setting/{Prelude,Profile,ParticleFlow,Linearised}.lean` | Riesz kernel, hypotheses, Vlasov/Newton flows, laws, likelihood, `T_s`, `U_{t,s}`, `A_t`, `Σ_t` |
| `RieszChaos/Infra/{Asymptotics,TV,Schatten,Gaussian,ProcessLimit}.lean` | Explicit asymptotics, paper TV, operator ideals and trace/log, Gaussian covariance shifts, CLT/tightness |
| `RieszChaos/Estimates/{Centring,Backward,Shells,ShortProof,Mid,Prediction,Sign,CutoffDeriv,Micro,LimitsRemark}.lean` | Section 2 estimates and Sections 3–4 |
| `RieszChaos/Main/{TheoremOverlap,TheoremProcess,TheoremMain}.lean` | Headline propagation results, conditional on `lem:micro` until Phase 3(b) |
| `RieszChaos/Variants/{ZeroDensity,MaxwellLayer,Concentration}.lean` | Section 5 |
| `RieszChaos/Loss/{Tubes,PathLoss}.lean` | Section 6 |
| `RieszChaos/Information/{Posterior,Fixed,ShortDense,VariantPower}.lean` | Section 7 |
| `RieszChaos/Soft/{Coefficient,Trajectory,GaussianApprox,Fraction,TheoremSoft,ExactCoulomb}.lean` | Section 8 and its unnumbered exact-flow extension |

Critical path: setting/flows → visits and operator estimates → `lem:backward`
and shell estimates → `lem:mid`/`lem:sign` → `lem:micro` →
`theo:overlap`/`theo:process` → `theo:main`. Separately,
`eq:encounter` + `lem:schatten` → `lem:tubes` → Sections 6–7. Section 8 uses
`lem:backward`, Schatten estimates and Gaussian process infrastructure.

## 3. Numbered statements

### B01 — `theo:main`, Theorem 1, TeX 140–156

* **Content:** Under `eq:base`, `1<α≤1.927`, and `eq:strong` when
  `α≥9−√51`, define `Σ_t := U_t U_t^*`; prove `Σ_t−I` is Hilbert–Schmidt,
  the uniform marginal-TV/Gaussian-TV formula `eq:TV`, the fixed-positive-time
  dichotomy `TV→0 ↔ k=o(N)`, and mutual contiguity of the full laws along
  arbitrary `t_N∈[0,T]`.
* **Dependencies:** definitions at 73–100, 130–138 and 168–194;
  `theo:process`, Gaussian density/projection argument 679–731, strict-loss
  argument 734–825 (`eq:encounter`, `lem:schatten`), product CLT.
* **Lean:** `RieszChaos.theorem_main` and separate HS/contiguity/strict-loss
  lemmas in `Main/TheoremMain.lean`.
* **Available:** Mathlib `MeasureTheory.tvDist`, `ProbabilityTheory.IsGaussian`;
  generic Part A `Setting/Densities.lean` (initial/product/marginal laws and
  log-ratio). **Must build:** HS covariance theory, Gaussian laws on countable
  products and their TV formula, contiguity limit, strict loss, projection.
* **Risk H:** infinite-dimensional Gaussian equivalence and the sequence-level
  quantifiers in `k=o(N)`; do not confuse `Σ_t` with `Σ_t−I`.

### B02 — unlabelled Remark 2, TeX 158–166

* **Content:** Time-shifted `eq:TV` and contiguity uniformly for `0≤s≤t≤T`,
  with `U_{t,s}`; necessity for fixed `s<t` and uniformly when `t−s` is bounded
  away from zero. The Gaussian expression is meaningful for all `1<α<2`;
  `1.927` is only a sufficient hypothesis for the particle theorem.
* **Dependencies:** B01 and all estimates uniformly in initial time; `U_{t,s}`
  from `eq:linear`.
* **Lean:** `RieszChaos.remark_timeShift` in `Main/TheoremMain.lean`, split
  into shifted assertion and Gaussian well-definedness lemmas.
* **Available/missing:** Part A generic `Infra/Flow/TimeDependent.lean` is a
  candidate for two-parameter flows; the uniform Gaussian argument and shifted
  particle estimates must be proved. No proof is supplied in the remark.
* **Risk M–H:** quantifier order and the distinction between the Gaussian
  expression's range and the propagation theorem's range.

### B03 — `theo:process`, Theorem 3, TeX 196–209

* **Content:** Under B01's assumptions and initial law `G_0`, jointly in
  `C([0,T])` for any finite list of time-dependent tests satisfying the stated
  continuity and uniform `C_b^1` bounds, prove `eq:joint` with the same
  isonormal noise in empirical field and likelihood, plus uniform-in-time
  convergence in probability of the field residual.
* **Dependencies:** `eq:log`, `eq:linear`, `A_t`, `m`, `I_2`; `lem:backward`,
  `lem:micro`, `eq:source`, `eq:primitive`, `eq:U`, stopping estimate
  `eq:stop`, approximation `eq:approx`, field estimate `eq:field`, quadratic
  CLT/tightness, Gaussian density identity.
* **Lean:** `theorem_process` in `Main/TheoremProcess.lean`; stopping removal,
  finite-time CLT and path tightness are separate nodes.
* **Available:** Mathlib `TendstoInDistribution`, Gaussian and product-measure
  API; Part A `Infra/Fluct/{Tightness,GaussianProcessAux,HilbertCLT,IidCLT,GaussianProcess,Sobolev}.lean`
  under the Gate 1 import permission. **Must build:** `I_2`, multiple-Wiener
  CLT, joint empirical/likelihood limit, stopping removal and scalar term.
  No result of `Short` or `Long` may be used directly.
* **Risk H:** process topology, common-noise coupling, double limits
  `N→∞`, `R↓0`, `M→∞`, and cited Dynkin–Mandelbaum result absent from Mathlib.

### B04 — `theo:overlap`, Theorem 4, TeX 225–233

* **Content:** For `α=2`, both profile hypotheses and `ω=19/400`, for every
  `ε>0` prove `eq:overlap` uniformly for `0≤s≤t≤T`: paper-TV is bounded by
  `C_ε N^ε (N^{-ω}+(t-s)N^ω)`.
* **Dependencies:** `lem:micro`'s Coulomb part `eq:microC`, `eq:source`,
  volume preservation and pathwise absolute continuity/Fubini (422–430).
* **Lean:** `theorem_overlap` in `Main/TheoremOverlap.lean`.
* **Available:** Mathlib measure map/pushforward and `MeasurePreserving`; Part
  A `Setting/Densities.lean` and generic flow lemmas where hypotheses match.
  **Must build:** singular Coulomb flow preliminaries and the entire micro
  estimate; generic Lipschitz Part A flow theorems cannot simply be applied.
* **Risk H:** the constant's `ε`-dependence, time-shifted product laws, and
  rigorous transport along collision-free paths.

### B05 — `lem:micro`, Lemma 5, TeX 396–417

* **Content:** (i) Subcritical smooth symmetric corrections with the iterated
  `R↓0`, `N→∞` estimate `eq:micro`; (ii) Coulomb bounded corrections with
  `eq:microC`, uniformly in time; (iii) the same Coulomb estimate for kernels
  built from a smooth polynomially bounded symbol `a_s`, allowing polynomial
  growth of positive-order log-density derivatives and using only a short time
  horizon `s+N^{-2ω}`.
* **Dependencies:** `eq:source`, shell/visit estimates, `eq:graph`,
  `eq:independent`, `lem:mid`, `lem:sign`, all of Sections 3–4 and the final
  truncation/general-symbol argument 1948–2016.
* **Lean:** `lemma_micro_subcritical`, `lemma_micro_coulomb`,
  `lemma_micro_symbol` in `Estimates/Micro.lean`.
* **Available:** Mathlib `eLpNorm`, `MemLp`, integration/calculus API; Part A
  `Infra/Potential/Schur.lean`, `Probability/Undecouple.lean`, `GLZ.lean`,
  `BernsteinRow.lean`, `MomentTail.lean`, and generic `Flow/Variation.lean` are
  candidates. **Must build:** nearly all analytic estimates and assembly.
* **Risk H:** the paper omits explicit time arguments and a precise regularity
  class for the corrections; preserve the double limit and the three claims.

### B06 — `lem:schatten`, Lemma 6, TeX 475–482

* **Content:** For `1<α≤2` under `eq:base`, uniformly bound `T_s` in Schatten
  `S_4` and prove the `O(t^2)` HS remainders for `U_t^*U_t−I+J_t` and
  `U_tU_t^*−I+J_t`.
* **Dependencies:** `eq:linear`, `J_t`, `eq:visits`, propagator integral
  equation, convolution bound and `‖AB‖_HS≤‖A‖_{S_4}‖B‖_{S_4}` (484–494).
* **Lean:** `lemma_schatten` in `Setting/Linearised.lean` or
  `Infra/Schatten.lean`; kernel convolution and propagator estimates separated.
* **Available:** Part A `Potential/LocalIntegrability.lean` and `Schur.lean`;
  Mathlib Hilbert-space/compact-operator API. **Must build:** genuine Schatten
  `S_4`/HS theory, kernel representation, trace ideal inequalities and the
  time-integrated estimates.
* **Risk H:** operator-ideal infrastructure and uniformity in `s,t`.

### B07 — `lem:backward`, Lemma 7, TeX 507–521

* **Content:** For regularised `T_s^R`, prove the backward equation for
  `P_{s,t}^R`, terminal condition, trace-log identity, particle transport
  identity `eq:backward`, and vanishing terminal-supremum error for fixed
  `R>0`, `1<α≤2`.
* **Dependencies:** `P,A,m` at 181–194 and 501–505; functional-calculus
  integral at 531; integration by parts; `eq:three`; coloured centred-sum
  bounds 548–558; Schur and `L^p` estimates.
* **Lean:** operator identities and `lemma_backward` in
  `Estimates/Backward.lean`; general coloured-moment lemma in `Centring.lean`.
* **Available:** Part A `Probability/Undecouple.lean`, `GLZ.lean`,
  `MomentInequalities.lean`, `Potential/Schur.lean`, `Flow/Variation.lean`.
  **Must build:** trace-log derivative, kernel integration by parts, exact
  remainder definition and its uniform estimate.
* **Risk H:** the extra `−E_s(x_i)` in `eq:three` must be derived from the
  force sum's `N−1` terms and its mean must be shown to vanish by centring.
  The uniform error statement fixes `s` by its outer supremum and quantifies
  only `t` in the inner supremum.

### B08 — `lem:mid`, Lemma 8, TeX 1012–1028

* **Content:** Under both profile hypotheses, the scale conditions at 999–1010,
  `H≥1`, `N^{-1}r^{-1+d}≪1`, `eq:mid0`, and the conditions that the quantities
  in `eq:mid1`–`eq:mid3` are `≪H`, construct symmetric `P_r^*` with the stated
  uniform, first-moment and transport-error bounds for some positive margin
  `σ`.
* **Dependencies:** `eq:lag`, `eq:shell`, `eq:grad`, `eq:weighted`,
  `eq:visits`; forward definitions `eq:mid1` (1042–1044), `eq:mid2`
  (1195–1201), `eq:mid3` (1221–1225); velocity translation and truncation.
* **Lean:** `lemma_mid` plus scale/translation/error lemmas in
  `Estimates/Mid.lean`; exponent checks are separate rational-arithmetic nodes.
* **Available:** Part A `Potential/Schur.lean`, `BernsteinRow.lean`, generic
  variation/undecoupling. **Must build:** translated characteristics,
  change-of-density argument, all four-index projections and truncation.
* **Risk H:** much of the context is outside the lemma and `H` is defined only
  in the scale discussion; all inherited smallness hypotheses must be explicit.

### B09 — `lem:sign`, Lemma 9, TeX 1717–1724

* **Content:** For at most 64 disjoint pair/triple blocks, arbitrary offsets in
  `[0,h]`, and multipliers satisfying the preceding prose (1711–1715), prove
  `eq:sign`: `M^{r'}(R_*^{2+d}/h)^r` up to arbitrary polynomial losses.
* **Dependencies:** predicted paths and `L_{ij}`, good set `eq:good`, link
  estimate `eq:links`, forest integration, cofactor/inverse expansion,
  integration by parts and graph contraction (1726–1819).
* **Lean:** `lemma_sign` in `Estimates/Sign.lean`, with forest Jacobian and
  block-integration lemmas in `Estimates/Prediction.lean`.
* **Available:** Part A variation/undecoupling candidates; Mathlib matrix,
  determinant and calculus API. **Must build:** predicted-flow inverse and
  cofactor bounds, vector-field adjoints, graph accounting.
* **Risk H:** the multiplier assumptions and meanings of `M,R_*,h,d` are
  inherited from prose; `r` is a block count here, not a radius.

### B10 — `rem:limits`, Remark 10, TeX 2018–2035

* **Content:** Derive the restrictions `d>2/31`, hence `α<60/31`, and for
  Coulomb `ω>3/64`, explicitly as limitations of these estimates, not
  optimality statements about the model.
* **Dependencies:** `eq:pairsize`, `eq:transcost`, `eq:close`, `eq:scales`,
  `eq:midtable`.
* **Lean:** rational exponent inequalities in `Estimates/LimitsRemark.lean`.
* **Available:** `norm_num`, `linarith`, `nlinarith` after clearing positive
  denominators. **Missing:** no external analysis, but derive rather than
  assume every algebraic implication.
* **Risk L–M:** exact decimals and positivity side conditions.

### B11 — `cor:zero`, Corollary 11, TeX 2045–2056

* **Content:** For a nonnegative uniformly Schwartz classical Vlasov solution
  satisfying `eq:flat`, extend `eq:TV`, mutual contiguity and the empirical
  field conclusions to `1<α≤1.927`, with score zero on the zero set, and prove
  `eq:overlap` at `α=2`. The likelihood at zeros and strict positivity of the
  limiting distance are expressly not asserted.
* **Dependencies:** `eq:flat`, regularisation 2063–2152, `lem:backward`,
  `lem:micro`, weighted Schur/visit/graph estimates and B01/B03/B04 arguments.
* **Lean:** `corollary_zero` in `Variants/ZeroDensity.lean`.
* **Available:** Part A `Probability/Entropy.lean`, `Pinsker.lean`,
  `Potential/Schur.lean`; Mathlib RN-density API. **Must build:** auxiliary
  positive envelope, propagation of flatness, weighted estimates, zero-set
  measurability and removal of the added mass.
* **Risk H:** `log f` and derivatives at zeros; never turn the excluded
  likelihood assertion into a hypothesis or conclusion.

### B12 — `theo:pathloss`, Theorem 12, TeX 2294–2313

* **Content:** In the Coulomb setting and for either reference law `Q_s` at
  2274–2292, obtain constants with the stated profile/`W`-dependence such that
  `eq:pathloss` holds for all `N≥2` and small positive `t`. If
  `t_N→0`, `t_N log N→λ∈(0,∞]`, prove the two liminf lower bounds involving
  `A=a√λ`, `V_N` and the path maximum; extend both right sides as one at
  `λ=∞`.
* **Dependencies:** `lem:tubes`, `eq:quadraticloss`, energy/collision bound,
  truncated `eq:field`, Hölder/time comparison, triangular CLT and Gaussian
  tail monotonicity (2360–2469).
* **Lean:** `theorem_pathloss` in `Loss/PathLoss.lean`; finite/infinite `λ`
  cases and both references separated.
* **Available:** Mathlib `gaussianReal`, normal CDF and CLT API; Part A
  `Probability/MomentTail.lean`, moment and α=2 transport candidates.
  **Must build:** quadratic-form tail comparison, measure changes on paths,
  energy-localised field estimate and normal-tail assembly.
* **Risk H:** make the probability measure explicit, define the RN density,
  handle `λ=∞` without extended-real junk, and prove measurability of suprema.

### B13 — `lem:tubes`, Lemma 13, TeX 2325–2335

* **Content:** For all sufficiently large `m`, construct centred orthonormal
  tests, at most `O(m^6)` of them, with `C_b^j` bounds `O_j(m^{3+j})`, such that
  for each `D_t∈{−J_t,U_tU_t^*−I,U_t^*U_t−I}` and
  `m^{-1/2}≤t≤t_*`, the squared matrix-entry sum is at least `ct log m`.
* **Dependencies:** `eq:encounter` and its stability, `lem:schatten`, bump grid,
  pair counting, Gram inverse square root (2337–2358).
* **Lean:** `lemma_tubes` in `Loss/Tubes.lean`.
* **Available:** Mathlib Hilbert-basis, matrix/Gram and calculus API; Part A
  local integrability/Schur candidates. **Must build:** explicit bumps,
  geometric-scale counting, orthonormalisation and Schatten absorption.
* **Risk H:** fix the measured inner product and centring against `f_0`, and
  expose constants and the threshold for `m`.

### B14 — `theo:fixed`, Theorem 14, TeX 2492–2509

* **Content:** For every integer `M≥6` and real `P≥1`, construct a positive
  `C^M` initial probability density and `T,C>0` satisfying `eq:fixed`, with the
  stated decay and score regularity. Also construct a probability distribution
  of smooth data satisfying `eq:fixed-inf` with
  `L_N=log N/log(2+log N)`, and deduce the prescribed-time almost-every-datum
  dyadic-`N` assertion after decreasing `c`.
* **Dependencies:** `lem:posterior`, `lem:tubes`, perturbation `eq:perturb`,
  regularity/Gram estimates, `eq:information`, `eq:average`, `eq:aff-mod`.
* **Lean:** `theorem_fixed` in `Information/Fixed.lean`; construction,
  distribution and dyadic assertion split into separate declarations.
* **Available:** Mathlib Gaussian/Hoeffding/filter API; Part A Bernstein,
  Hoeffding and α=2 transport candidates. **Must build:** short-time regularity
  iteration, Gram/HS lower bound, random data space and affinity modulus.
* **Risk H:** quantify all sufficiently large `N`, both choices of `Q_t`, and
  the exact order among datum, time, `c` and dyadic `N`.

### B15 — `lem:posterior`, Lemma 15, TeX 2528–2545

* **Content:** Under the numerical scale hypotheses, uniform spectral bounds on
  the Fisher matrices on the doubled parameter box and `eq:param-der`, for
  `p=k/N≥1/2` and uniform parameter prove `eq:post` for averaged affinity;
  for `k=N` remove the positive part.
* **Dependencies:** Fisher/affinity definitions 2518–2526; Gaussian and mixture
  affinity comparison 2558–2581; good-point/Hoeffding estimate 2583–2597;
  growing-dimensional quadratic/cube approximation 2599–2627.
* **Lean:** `lemma_posterior` in `Information/Posterior.lean`.
* **Available:** Mathlib `multivariateGaussian`, finite-dimensional matrices,
  `IsGaussian`; Part A `Probability/Hoeffding.lean`. **Must build:** specialised
  Gaussian-mixture affinity bound, positive-part functional calculus and the
  uniform local approximation. The van-der-Vaart citation is not a ready-made
  theorem for growing dimension.
* **Risk H:** `H_0,H_t` depend on `η`; expose `c,C,C_*`, doubled-box infimum,
  and uniformity of `o(1)`.

### B16 — `cor:short`, Corollary 16, TeX 2767–2773

* **Content:** If full-law TV tends to zero for every datum in the fixed finite
  regularity class, then `t_N log N→0`. If `t_N log N` is unbounded, construct
  one fixed smooth datum for which TV tends to one along a subsequence.
* **Dependencies:** B14/B15 and `eq:average`; affinity-TV comparison and
  dominated convergence; dyadic scales at 2775–2791.
* **Lean:** `corollary_short` in `Information/ShortDense.lean`.
* **Available:** filter/Tendsto and elementary affinity arguments; no new
  analytic library fact beyond earlier nodes.
* **Risk M–H:** distinguish convergence for all data from existence of one
  datum/subsequence and do not strengthen “unbounded” to convergence to `∞`.

### B17 — `cor:dense`, Corollary 17, TeX 2793–2807

* **Content:** For every `A>0`, find `T_A>0` such that for `k_N/N→1`,
  `1≤r_N=o(R_N)` with `R_N=log(N/max(1,N−k_N))`, and countable dense
  `D⊂(0,T_A]`, a dense `G_δ` of profiles in `O_A` has a subsequence with
  marginal likelihood divided by `r_N` tending to `+∞` in probability,
  simultaneously on `D` and almost every time. Prove the almost-sure random
  perturbation version with support in any prescribed neighbourhood of zero.
* **Dependencies:** B13–B15, `eq:encounter`, uniform short-time regularity,
  positive-part compression, `eq:post`, L1 continuity and Baire argument
  2809–2888.
* **Lean:** `corollary_dense` in `Information/ShortDense.lean`; topology and
  perturbation-measure infrastructure separated.
* **Available:** Mathlib Baire category (`Topology/Baire/Lemmas.lean`) and
  measure API. **Must build:** the specified Fréchet topology on bounded smooth
  functions, open/dense conditions, random perturbations and Fubini argument.
* **Risk H:** topology on `C_b^∞`, subsequence dependence and precise meaning
  of “almost every” (Lebesgue time).

### B18 — `prop:variant`, Proposition 18, TeX 2898–2911

* **Content:** Redefine both systems with
  `K_N=x|x|^{-1−α_N}χ_*(|x|/ρ_N)`, including `ρ_N=0`. Prove: (i) fixed smooth
  datum and time with TV→1 along a subsequence when `α_N→2`, `α_N≤2`,
  `ρ_N→0`; (ii) the finite-regularity assertion `eq:fixed` under the
  quantitative cutoff/exponent conditions; (iii) for fixed `2<α<3` and no
  cutoff, a fixed smooth datum with the double-exponential likelihood bound.
* **Dependencies:** B13–B15, `lem:posterior`, remainder argument 2913–2954,
  kernel time integrals, geometric scales and `eq:aff-mod`.
* **Lean:** three declarations in `Information/VariantPower.lean`.
* **Available:** Part A local integrability/regularisation candidates and the
  Gaussian/affinity API above. **Must build:** time-integrated kernel HS bound
  for `α>2`, cutoff perturbation and affinity grid argument.
* **Risk H:** specify that `F_t,Q_t,Λ_t` use `K_N`, keep the datum independent
  of `N`, and handle the omitted infinite terms in the minimum.

### B19 — `theo:soft`, Theorem 19, TeX 3020–3039

* **Content:** Under the regularised setup at 2986–3018 and `0<σ<1/3`, find a
  sufficiently small `T` with the stated dependencies. For each fixed `M>0`,
  prove jointly the centred/rescaled likelihood limit `B(2β(t))` and the
  initial-layer limit `κu+\widetilde B(2κu)` with independent Brownian motions;
  prove uniform `eq:softTV` with argument `(k/N)√(ℓβ(t)/2)`.
* **Dependencies:** coefficient `I_s,β,κ`, `eq:softHS`, `eq:softcross`,
  `eq:softmean`, `eq:softgrad`, `eq:softerror`, `eq:softpath`,
  `eq:softreplacement`, fourth moments/tightness, `eq:softreverse`, Gaussian
  conditioning and truncation (3047–3351).
* **Lean:** `theorem_soft` in `Soft/TheoremSoft.lean`; coefficient, trajectory,
  Gaussian approximation and fraction-TV results in separate modules.
* **Available:** Mathlib Gaussian/normal-CDF and Brownian predicates
  (`IsPreBrownianReal`, `IsBrownianReal`), clean Part A tightness and moment
  candidates. **Must build:** Brownian process laws on path space, Landau
  coefficient identities, Schatten expansion, quantitative Gaussian replacement
  and projection.
* **Risk H:** regularised versus exact profile notation, positivity/integrability
  of `I_s`, Brownian construction and joint process convergence.

## 4. Required unnumbered mathematical nodes

These are in scope because they are definitions or proof obligations, not
literature discussion:

* **Setting:** `eq:newton` (73–76), `eq:vlasov` (88–92), `eq:log` (97–100),
  `eq:base` (107–114), `eq:strong` (117–120), `eq:linear` (172–175), empirical
  field/`I_2`/`m` (181–194). The assertion at 217–220 that Coulomb
  `Σ_t−I` is not HS at positive time is part of strict loss.
* **Section 2:** `eq:source` (384–386), cutoff notation (389–393),
  `eq:visits` (434–447), `eq:primitive` (455–459), `eq:U` (465–468),
  `eq:three` and coloured moments (538–558), `eq:stop` (606–609),
  `eq:approx` (613–617), `eq:field` (655–659), Gaussian projection (679–731),
  `eq:encounter` and stability (740–794), strict loss (796–825).
* **Section 3:** shell definitions/`eq:lag` (831–852), `eq:shell`,
  `eq:grad` (856–864), `eq:weighted` (874–877), `eq:graph` (884–886),
  `eq:independent` (909–913), `eq:affine` (920–923), truncation (934–943),
  exact scale tables (956–982, 1258–1266), and `eq:mid0`–`eq:mid3`.
* **Section 4:** prediction definitions and `eq:curl`/`eq:update`
  (1275–1317), `eq:caps`, `eq:close`, `eq:good`, properties (i)–(ii) and
  `eq:links` (1332–1456), forest visits and `eq:twopred` (1458–1489),
  switch estimates `eq:switch`, `eq:switchweight`, `eq:discard` (1491–1550),
  `eq:J`, `eq:trpred`, `eq:row`, `eq:transcost` (1564–1704),
  `eq:triangle`, `eq:swcost`, `eq:twovis`,
  `eq:triple`, `eq:pairsize` and final moment/truncation (1821–2016).
* **Section 5:** `eq:maxwell` (2162–2166, proof 2168–2232) as
  `MaxwellLayer.lean`; the conditional concentration criterion and its weak
  propagation consequence (2235–2269) as `Concentration.lean`. The condition is
  explicitly still open: prove only the implication, never the condition.
* **Section 6:** `eq:quadraticloss` (2375–2378), energy-localised field bound
  (2405–2425), time comparison and triangular-array CLT (2427–2469).
* **Section 7:** Gaussian-mixture affinity bound, `eq:information`,
  `eq:average`, `eq:aff-mod`, and the positive-part compression in
  `cor:dense` are separate proof nodes.
* **Section 8:** positivity of `I_s` (3013–3018), spatial tensor identity
  (3073–3076), Schatten estimates (3112–3127), and all displayed claims listed
  under B19. The exact-Coulomb identity and its error bounds (3354–3396) form
  an additional unnumbered result in `Soft/ExactCoulomb.lean`.

## 5. Infrastructure that Mathlib/Part A does not supply outright

1. **Singular Riesz particle flow:** global existence/uniqueness off collision
   initial data, energy conservation, collision exclusion, measurable volume
   preservation for `1<α<3`; general-α Vlasov characteristics. Part A's generic
   Lipschitz flows do not discharge this, and its VP results are Coulomb/cutoff
   specific (TeX 76–80 only sketches the assertion).
2. **Operator ideals:** Schatten norms, HS inner product, trace class and
   trace-log functional calculus, polar decomposition and the needed kernel
   representations.
3. **Gaussian shifts and quadratic limits:** countable-product covariance
   laws, density/TV/affinity formulas, `I_2`, multiple-Wiener CLT and common
   noise coupling. Bogachev and Dynkin–Mandelbaum are cited at 694 and 631 but
   their required special cases must be proved.
4. **Process limits:** quadratic-Gaussian process path construction and
   Brownian laws on continuous paths. The Gate 1 orders permit Part A's four
   `Infra.Fluct` CLT/process modules; use only their general statements, never
   a result of `Short` or `Long` directly.
5. **Prediction/graph machinery:** velocity-dependent curl flows, iterated
   path derivatives, cofactor inversion, forest Jacobians and moment bounds.
6. **Growing-dimensional information theory:** the specialised Gaussian
   mixture/affinity and local quadratic approximation in `lem:posterior`.
7. **Function-space/probability layer:** the Fréchet topology for `cor:dense`,
   probability measures on data, and explicit asymptotic/scale bundles.

## 6. Statement issues and paper gaps to carry to Phase 2

* **SI-1 (resolved; `eq:three`, TeX 535–546):** the TeX is correct. Since the
  force sum has `N−1` terms, its discrepancy contains an additional `−E_s/N`;
  in the repeated-pair sum this supplies the printed `−E_s(x_i)`. Its mean
  against `g_ij` vanishes because `P` is centred in `j`.
* **SI-2 (resolved; `lem:backward`, TeX 520):** the TeX is correct. Formalise
  the explicit uniform statement: for every `η>0`, eventually in `N`, for all
  `s∈[0,T]`, the `G_s`-expectation of `sup_{t∈[s,T]} |E_{s,t}|` is at most `η`.
* **SI-3 (`lem:micro`, 396–417):** time dependence, regularity and “bounded”
  correction are implicit. Do not guess a weaker meaning to make proofs pass.
* **SI-4 (`lem:mid`, 987–1028):** forward references and inherited scale
  relations must be bundled without changing their force.
* **SI-5 (`theo:pathloss`, 2274–2313):** probability measure, RN densities,
  all-large-`N` versus bounded-time cases, and `λ=∞` need explicit treatment.
* **SI-6 (`theo:fixed`, 2492–2509):** the function-space distribution and
  almost-every-datum/dyadic-`N` quantifiers need a faithful formal reading.
* **SI-7 (Section 8, 2986–3018 and 3354–3396):** the main theorem uses the
  regularised problem; the final subsection switches to exact Coulomb and
  strengthens `σ<1/3` to `σ<1/6`. Keep these as different statements.
* **SI-8 (external citations):** no cited result may become an axiom. Required
  specialisations of Gaussian measure equivalence, multiple-Wiener CLT and
  local Gaussian approximation are explicit open nodes above.
* **SI-9 (Section 3 exponent table, 1252–1266):** exact rational substitution
  gives maximum `eq:mid3` exponents `-0.048869566…` at `(.073,.5612)` and
  `-0.0785` at `(0,.5457)`, whereas the table prints `-0.019` and `-0.012`.
  The printed values are less negative and hence still valid cruder upper
  bounds, but they are not the direct substitution/max values claimed by the
  prose. Rederive every cell and log the table imprecision; there is no sign
  error and no need to weaken `lem:mid`.
* **SI-10 (regularity derivations, especially 1060–1225):** as confirmed by
  the Gate 1 orders, uniform Schwartz regularity in `eq:base` yields bounded
  derivatives of the field and characteristics. Derive the required bounds;
  no additional regularity hypothesis is permitted.
* **SI-11 (Section 8 proof obligations):** the spatial tensor identity at
  3073–3076 needs a full distribution or direct-cutoff proof, and continuity
  of `s↦I_s`/`β` needs a dominated-convergence argument from the smoothness
  hypotheses. The Schatten interpolation at 3111–3128 is consistent:
  `(√t)^(2/q)(ta)^(1−2/q)=t^(1−1/q)a^(1−2/q)`. The exact-Coulomb mismatch
  product is explicitly discussed at 3376–3378 and must be included in the
  formal error bookkeeping rather than reported as absent from the paper.

## 7. Phase gates and proof order

Gate 1 approves this inventory and architecture. Phase 2 elaborates definitions
and all B01–B19 plus required unnumbered claims with `sorry`, followed by an
independent statement audit in `AUDIT.md`; approval freezes them. Phase 3(a)
proves Section 2 and derives B01/B03/B04 conditionally on B05; Phase 3(b)
proves Sections 3–4 and discharges B05, making (a) unconditional; Gate 3 is
then requested. Section 5 continues while waiting, followed by Sections 6–8.
