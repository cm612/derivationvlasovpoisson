# Interface decisions for Team B tracking

## S1: the `n/N` interaction strength and kernel

`trkS1_forceFactor_eq` uses `I.c = n/N` and `I.K = (n/N) • kC`.
Part C's `force` divides the sum of `I.K` by the actual particle count `n`, so this gives
`(1/n)(n/N) kC = (1/N) kC`, exactly the stopped subsystem in PLAN.md.  An earlier draft
paired `I.c = n/N` with `I.K = kC`; that was incompatible with `wholeInteraction`, whose
kernel already contains the strength `c`, and was corrected before Gate 1.

## S2: Carathéodory and differentiability hypotheses

The fixed-noise `C¹` flow is stated for fields which are bounded and spatially Lipschitz on
`[0,T]`, and additionally `C¹` in space and measurable in time.  Spatial Lipschitzness alone
does not make the endpoint map `C¹`, and time measurability is needed for the integral equation.
The initial density in `trkS2FInDensity` is measurable, as in frozen `IsData`.  Constants are
chosen before `ν`, uniformly for `0 ≤ ν ≤ 1`.

## F2: distributional `DK` in the response term

`trkF2_DKQ` is the A2 distributional convolution based on the absolutely convergent pairing
with `Dφ_a`.  The earlier nested Bochner integral of raw `fderiv kC` is divergent for ordinary
nonzero smooth inputs and would make the response term vanish by Lean's default integral value.
The reference flow is fixed before the particle solution and agrees with `IsData.γ` only almost
everywhere under `oneLaw`.

## H4: hypotheses for the descending comparison

The comparison with `exp (k*l + j)` takes the integrated `Y_k` inequality and the initial
`Y_k(0)` bound for every `k' ≤ n`, not just for one outer label.  This is required by the
paper's descending induction and makes the H3 inputs explicit; the conclusions remain the
frozen `eq:exp` and `eq:joint` bounds.

## V4: measurability of the reference transition

`trkV4_RefFlow` requires the terminal position to be `W`-aemeasurable in the fresh noise,
as in F2.  This is necessary for `trkV4_P` and the first-marginal equation to use genuine
Bochner expectations.  The flow is still chosen before the particle solution, and its
agreement with `IsData.γ` is only almost everywhere under `oneLaw`.

## X2: shared component scale

`trkX2All` exports `trkX2Shared`, which chooses one `c` and one `L0` for the omega tail,
the `Z_*` moments and the `D_*` moments.  X3's pathwise estimate uses that same `R = cℓ`;
three independent existentials would not provide a usable common component decomposition.

## H1: parenthesize the source integral in the weak formulation

`trkH1Weak` now writes `(∫ z, S u z * ψ z)` before the flux sum.  Without these
parentheses Lean absorbs `∑ i, ...` into the source integrand; then `S=0`, `g=0` and a
flux with nonzero velocity divergence satisfy the malformed weak predicate but violate the
required mollified inequality.  The correction restores the paper's intended sum of the
source integral and the flux integrals, and leaves every other H1 formula unchanged.

## H1: parenthesize the source integral in the energy conclusion

The conclusion of `trkH1All` now writes `(∫ z, q * g^(q-1) * S * w)` before the
quadratic-flux term.  Without these parentheses the latter is a constant added to the source
integrand.  On the infinite-measure phase space a nonzero constant makes that Bochner
integral non-integrable and hence zero in Lean, so the malformed conclusion can discard the
positive flux term needed in the energy estimate.  The correction is the unique parsing
change matching the separate source and flux terms in the mollified inequality and the
paper (TeX 329--345); no hypothesis, coefficient or quantifier is changed.

## V2: measurability in the finite Gaussian facts

The original `trkV2GaussianFacts` did not require `Z` or `U` to be measurable.
That made `trkV2Linear` false: on `Fin 3` with the σ-algebra whose fibres are
`{0}` and `{1,2}` and `Q = (1/2) δ₀ + (1/2) δ₁`, take `A = ∅`, `M = 0`,
`Z = (2,2,0)` and `U = (0,0,2)`.  The original Gaussian facts hold, but the first
linear conclusion has left side `1` and right side `0`.  A Lean proof of
`¬ trkV2Linear` and `¬ trkV2All` was independently compiled before this repair;
its axioms were only `propext`, `Classical.choice` and `Quot.sound`.

`trkV2GaussianFacts` now includes `AEMeasurable U Q` and `AEMeasurable Z Q`.
These are required for the lintegrals to be genuine expectations and for the
Cauchy–Schwarz and change-of-density arguments.  The a.e. measurability also lets
proofs replace `U,Z` by measurable representatives without changing any integral
or a.e. hypothesis.  No conclusion, constant or quantifier in `Statements.lean`
changes, and there were no existing V2 proof files to migrate.

## H3: the one-variable `A`-norm requires `q ≥ 4`

The original H3 interface allowed `q = 3`.  That is false for every H3 mollifier:
A1 gives `A = (1 - θ(|x|)) K`, and continuity with `θ(0) = 0` gives
`‖A(x)‖ ≥ |x|⁻² / 2` on a punctured ball around the origin.  Thus the `L^{3/2}`
norm is infinite.  A Lean proof of `trkH3_A_norm_q3_eq_top` and the literal
negation of the `q = 3` inequality was independently rebuilt; all 16 declarations
in that proof and the companion `q ≥ 4` estimate use only standard axioms.

The case is not vacuous: for `N = 8, …, 17`, `q = ⌈log(e+N)⌉ = 3` and `InRange`
is nonempty (for `L₀` sufficiently close to `2b+1`).  `trkH3All` therefore now
requires `4 ≤ q`.  The new `trkH3_ANorm_clause_q4` proves the repaired fourth
conjunct with `C = max (12π) (exp 1)`; `trkH3_A_norm_le` supplies the `12π`
estimate and `trkH3_a_rpow_le_exp_mul` the elementary comparison.

The projection weight `wtensor m (lam T)` was also checked against TeX lines
305--319: the paper defines `λ_* = λ(T)` for `w`, so its use is intentional and
is not changed by this repair.  No final `Statements.lean` declaration changes.

## H4: horizon of the integrated inequality and comparison

`trkH4_Yineq` now takes the outer backward horizon `t` explicitly and quantifies
`0 ≤ s ≤ r ≤ t`.  Previously it quantified over every internal horizon up to `T`,
so `trkH4All` demanded the inequality even where `trkH4_Backward` supplies no PDE.
The integrated comparison now concludes only for `r ∈ Icc 0 t`, as in TeX lines
320--359, rather than `Icc 0 T`.  The premise and conclusion receive the same
horizon; no coefficient or frozen headline claim is changed.

H4 also uses `4 ≤ q`, matching the repaired H3 projection estimate on which its
proof depends.  The original `3 ≤ q` is invalid for the required one-variable
`A`-norm argument documented above; this is a dependency repair, not a separate
claim that every H4 conjunct is false at `q = 3`.

## X3: the exceptional pathwise bound is almost sure

`trkX3PathwiseS` now requires its inequality only for almost every sample under
`sampleLaw`, rather than for every sample.  `Solves` itself is an a.e. statement.
On a null sample one can move a particle's position at a positive time arbitrarily
far while leaving velocities and other points fixed: this preserves `Solves`, can
trigger `trkX1_tau ≤ T`, and makes `trackSup` infinite while the right-hand energy
and component terms remain finite.  Thus the old pointwise proposition was false.
The a.e. form is the way TeX lines 800--801 use the estimate.  This is a documented
source-counterexample audit, not a new Lean counterexample module, and no frozen
`Statements.lean` declaration changes.

## STATEMENT_ISSUE H3: the flux needs a canonical representative

The flux clause of `trkH3All` formerly universally quantified over every `J` satisfying
`trkH3_Jrepr`.  That pairing only tests `J` against velocity gradients.  Adding a
compactly supported vector field independent of velocity leaves the pairing unchanged
by integration by parts, but changes `trkH3_fluxNorm`; arbitrary amplitudes are allowed.
Thus the gradient pairing does not determine the pointwise norm in the old clause.

The clause now asserts the existence of one `J` satisfying both `trkH3_Jrepr` and the
weighted norm estimate.  This is the representative obtained by disintegrating the
weighted marginal in TeX lines 311--318, and is the form needed to prove the integrated
inequality in H4.  The projection, initial-bound and A-norm clauses, all constants and
all frozen `Statements.lean` declarations are unchanged.

Correction to the earlier projection note: the monotonicity argument was backwards.
Since `trkH3_wtensor` is smaller than the inverse spatial weight, its dual norm is
smaller, so the natural inverse-spatial Hölder estimate does not by itself imply the
stated bound.  The additional factor `exp (-λ(T) |v|²)` is not free.  The projection
remains open and requires the exterior kinetic-energy estimate from TeX lines 313--315:
`𝔥_{k+j}-𝔥_k` must absorb the extra Gaussian factor, or an equivalent moment bound.
The current projection statement is retained pending that analytic input; no false
monotonicity proof is claimed.

## STATEMENT_ISSUE R1: the mollifier is smooth, not analytic

`trkR1IsMollifier` used `ContDiff ℝ ⊤ φ` without a type ascription. In Mathlib
4.37.0 the differentiability index is `WithTop ℕ∞`: its bare `⊤` is the analytic
index `ω`, whereas `(⊤ : ℕ∞)` coerces to the smooth index `∞`. Thus the old R1
predicate required an analytic function vanishing outside a ball. The identity
theorem forces such a function to vanish identically, contradicting `∫ φ = 1`;
R1 and the R2/R3 statements using this predicate were therefore vacuous.

The predicate now uses `ContDiff ℝ (⊤ : ℕ∞) φ`, exactly as the A1, A2, A4, H3,
H4 and other tracking mollifier predicates already do. This matches the smooth
mollifier in TeX line 178. No conclusion, constant, quantifier or frozen
`Statements.lean` declaration changes; the repair strengthens the R1/R2/R3
universal statements from an empty analytic class to the intended smooth class.

## STATEMENT_ISSUE H4: absorb the complete constant comparison coefficient

The descending comparison must absorb `C k (1 + q B² / ν)` from `trkH4_Yineq`.
The old premise only required `3*C < C1`, which does not uniformly dominate that
coefficient.  For example, `N=27`, `b=1/100`, `L0=103/100`, `ν=3/5` satisfy
`InRange` (the lower endpoint is approximately `0.52222`) and give `q=4` and
`q*B²/ν ≈ 3.89001`.  Hence `1+q*B²/ν > 3` in an attainable case.

The comparison now additionally requires `C * (1 + q*B²/ν) < C1`.  This is precisely
the coefficient used by the integrated inequality; the original `3*C < C1` and the C2
condition are retained.  The separate `eq:exp` and `eq:joint` conjuncts, the frozen
headline claims, and `trkH4_Yineq` itself are unchanged.  A proof may still choose
larger C1,C2 when deriving the headline bounds.

## P2: H1 has a time-dependent drift

The static H1 drift could not be instantiated by the H2/H4 drift, which contains
`E t`.  The new `VPFPChaos.Tracking.H1Time.Interface` defines `trkH1WeakTime` and
`trkH1AllTime` for `b : ℝ → (Fin k → Phase) → Fin k → Pos`: the generator and the
energy bracket evaluate `b u z`.  Every time slice has the same spatial Lipschitz
constant, the drift is jointly measurable, and compact phase sets have bounds
uniform for `u ∈ [0,T]`.  The existing position-only hypothesis is retained at
every time because `energy_static` requires velocity divergence zero; it holds
for the intended external-field plus interaction drift.  `E` is not added to the
flux.

`trkH1_all_time : trkH1AllTime` proves the repaired statement by the same
mollified-energy and dominated-convergence argument with uniform time bounds.
`trkH1_all_of_time : trkH1AllTime → trkH1All` recovers the original static-drift
theorem by taking a constant family.  The proof uses the compact bound only on
the support of `g` and its thickenings.  The old interface and Assembly are
unchanged, and no frozen `Statements.lean` declaration changes.

## P1: repair the H3 projection and its test measurability

The old projection used `𝔥_{k+j}(z,y)` in the left exponential and assumed only
positivity of `lam`.  It is false: the chief's linear backward test and
`Φ = 1_{|v|≥1}` give a fixed positive left side while the right side tends to
zero as `lam T → ∞`.  The left exponential is now `𝔥_k(z)`, and `trkH3All`
assumes `trkH4_lamODE lam T` (with `Interface.H3` importing `Interface.H4`).
This permits the entropy/Gaussian domination followed by Hölder; no exterior
kinetic-moment estimate is assumed.

The projection also requires `Measurable (Function.uncurry Φ)` in addition to
`Φ ≥ 0`: weighted Hölder and the product-lintegral computation cannot be made
for an arbitrary nonmeasurable test.  Identifying the real Bochner `Y` with the
corresponding ENNReal moment requires integrability of the weighted marginal;
this must be derived from the stopped bounds and the repaired backward growth
hypotheses and remains an explicit proof obligation, not a hidden interface
assumption.  No frozen `Statements.lean` declaration changes.

## P4: constant order in H3 and H4

`trkH3All` and `trkH4All` now read
`∃ C, 0 < C ∧ ∀ b > 0, ∃ L0 > 2*b+1, ∀ N ν, 2 ≤ N → InRange L0 ν N → ...`
instead of quantifying `∀ L0 > 2*b+1` after `∃ C` and `∀ b`.  The comparison
needs `l ≤ l_*`, hence `L0` large depending on `C`; the old universal order
was too strong.  The explicit `4 ≤ q` hypothesis is dropped: for the new
existential `L0` one may force `N ≥ 28`, hence `q = ⌈log(e+N)⌉ ≥ 4`.
The variant retaining `4 ≤ q` was independently compiled and proved
equivalent; the old-order statements imply the repaired ones.  `Assembly`
still closes with the repaired interfaces (it only uses terminal bundles).
No frozen `Statements.lean` declaration changes.

## P3: common `RefData` and local backward regularity

The common file `VPFPChaos.Tracking.RefData` defines `trkP3_RefData`: the frozen
`IsData` fields without `field_eq`, joint smoothness of `E` in `(t,x)`, and the
defect bound `‖K*ρ_t - E_t‖ ≤ C₀' N^{-1/3}`.  H2, H3, H4, F2 and F3 now take
`∀ C₀' > 0, trkP3_RefData ...` after `InRange`.  The terminal claims retain
`IsData`; the approximation is used only at their limits.  Existing downstream
F3 consumers were migrated where required.

The common `trkP3_Backward` replaces global `ContDiff ℝ 2` by joint `C²`
regularity on `[0,t] × Phase`, keeps the backward equation and `G = ∇_v u`,
and adds uniform bounds for `u` and `G` on that slab.  H2/H3/H4 use this
predicate by abbreviation.  The MGF support proof explicitly takes `0 ≤ t`
when restricting to the slab boundary; no global smoothness is inferred.

P3(i) is proved by `trkP3_isData_approx`: joint space-time mollification and a
scale choice give `RefData` with defect at most `C₀' N^{-1/3}`, uniformly small
field error and small `L¹` reference-position error.  P3(ii) is reduced, not
closed: `trkP3_u_bounded` and `trkP3_grad_bounded` are proved, and
`trkP3_backward_of_RefData_core` discharges the obligation from
`trkP3_BackwardCore_of_RefData`.  The remaining core is precisely joint `C²`
regularity and the backward Kolmogorov equation for `P_{s,t}J_a`, shared with
A4's analytic backward-regularity obstruction.  No H2–H4 or A4 block closure
is claimed, and no frozen `Statements.lean` declaration changes.

## P3: nonterminal V/R/X interfaces and the canonical V4 flow

The nonterminal V1, V3 and V4 interfaces now use
`∀ C₀' > 0, trkP3_RefData ...` after the existing range hypotheses.  These are
interface migrations only, not new Gate 3 proof directions.  V1 has no backward
flow derivative and needs no additional `Backward` premise.  The terminal
`TVClaim`, `TrackUpperClaim`, `PathClaim` and `WpClaim` retain `IsData`.
R2, R3, X1, X2 and X3 retain their current interfaces pending migration of their
proof libraries: the mechanical interface edit is not sufficient, notably for R3's
exact `field_eq` argument.  No weaker replacement proof is claimed.

V4 required a structural repair: `trkV4FirstMarginal` no longer existentially
chooses an arbitrary reference flow.  It uses `trkV4_canonicalFlow`, the
canonical S2 flow of the smooth `RefData` field, and explicitly assumes the P3
backward-test predicate for that flow's transition tests.
`trkV4_canonicalFlow_refFlow` proves the reference equations, terminal
measurability and almost-every agreement with `γ`; the transition and gradient
identities and `C¹` endpoint regularity are proved.  The remaining
`trkV4_BackwardTests_of_RefData` is the general-`ξ` joint-C²/backward-PDE core,
not a proved theorem.  The first-marginal, B2, projection and TV claims remain
open.  Deterministic V1 shell/cost reductions are also included; V1Shell and
V1Cost themselves remain open.

## STATEMENT_ISSUE H2: parenthesize the outer interaction sum

Without parentheses around the sum scaled by `α/N`, Lean parsed the final
`ν * α² * ∑_{j>k} |G_j|²` inside the `else` branch of the outer interaction sum.
Thus the literal source was the TeX source plus
`((k*α/N) - 1) * ν*α²*∑_{j>k}|G_j|²`, as independently proved by
`trkH2_source_const`.  The outer interaction sum is now parenthesized, matching
TeX lines 283--285 and the proved weighted-generator identity.  No coefficient,
quantifier or frozen `Statements.lean` declaration changes.

## P3 follow-up: preserve the time-Hölder field in `RefData`

The F3 mesh modulus needs more than smoothness and the defect bound: at step
`N^{-5}`, an uncontrolled `N^{-1/3}` defect dwarfs `h^{1/4}`.  `trkP3_RefData`
therefore also carries `time_holder : ∃ Cfin ≥ 0, ∀ s,t ∈ [0,T],
‖E s x - E t x‖ ≤ Cfin |s-t|^{1/4}`.  `trkP3_mollField_time_holder` proves that
the clamped joint space-time mollification preserves exactly the same `Cfin`:
the difference is an average of differences at clamped times, clamping is
nonexpansive, and the bump kernel is nonnegative with integral one.
`RefDataApprox` discharges the new field with that lemma, leaving every former
conclusion unchanged.  No F3 block closure is claimed.

## Q1: defect and time-Hölder inputs precede output constants

The defect terms in F2, F3, V1Cost, V3Swap and the three nonterminal V4 clauses can
contain the prescribed `C₀'`.  Their existential output constants must therefore be
allowed to depend on `C₀'`.  In each of these interfaces `∀ C₀' > 0` now occurs before
the relevant existential output block, while remaining outside `∀ N, ν` and the data.
This is the Q1 repair: it preserves every prescribed positive tolerance and changes no
conclusion, rather than hiding an existential choice of `C₀'` inside the particle/data
scope.  H2, H3, H4 and V1Shell need no such repair and are unchanged.

F3, V1Cost, V3Swap and the three nonterminal V4 clauses also take an explicit
time-Hölder constant `CS ≥ 0` before their existential output blocks and assume the
corresponding `CS |s-t|^{1/4}` bound after `RefData`.  F3's modulus, survival and
stopping constants depend on `CS`; the V-clauses inherit that dependence through
`eq:stop` (TeX 482, 528--541 and 566--568).  Leaving `CS` as a per-datum existential
witness after those output constants would not permit the paper's composition.  F2 and
V1Shell do not consume `eq:stop` and need no `CS` binder.  The X3 stop bridge exposes
the same F3 inputs.  The terminal `IsData` clauses, `TVClaim` and the Assembly
proposition are unchanged; P3(i) supplies the explicit time-Hölder bound when those
terminal clauses are instantiated.  No F2/F3 or V-block closure is claimed.

## P5: the backward equation is interior to the time slab

`trkP3_Backward` and `trkP3_BackwardCore` now require the backward Kolmogorov equation
only for `s ∈ Ioo 0 t`, while retaining joint `C²` regularity on the closed slab
`[0,t] × Phase`.  A two-sided `fderiv` equation at `s = 0` is false in general: with
noise frozen for negative times, the left derivative misses at least the term
`-ν Δ_v u`.  Continuity on the closed slab supplies the endpoint statements needed by
the integrated arguments.  The H2 and F2 consumers already use the equation only on
the interior; no frozen headline claim changes.

## P6: bounded derivatives of the regular field

`trkP3_RefData` now asks, for every `j : ℕ`, for some real `M_j` bounding
`iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2)` on `[0,T] × Pos`.  Smoothness
alone does not control `E[D²X]`; the joint space-time mollified field has these
bounds.  They are qualitative inputs only: they remain existentially quantified per
datum and no constant in a conclusion may depend on `M_j`.  `RefDataApprox` discharges
this field through `trkP3_mollField_iteratedFDeriv_bound`, with no change to its
approximation error or to any frozen headline claim.

## P7: F1's threshold precedes the F3 regularity tolerances

`trkF3All` now chooses `M0 > 0` before `CS` and `C₀'`, since `M0` comes only from F1.
The remaining F3 constants may still depend on those two inputs.  The X3 bridge keeps
its existing proposition but obtains `M0` from F3 before introducing `CS` and `C₀'`.
The V1/V3/V4 constant-order repair is deferred until those blocks start; no V, R2, R3
or X block is started by this change, and no terminal `IsData` claim changes.

## P8: fix the initial backward-growth rate before H3/H4 constants

`trkH3All` and `trkH4All`, and all four `trkH3Close` residual propositions, now write
`∀ lam0, 0 < lam0 → lam0 < min (κ/2) (1/2) → ∃ C, …` before their output constants.
The later backward weight still satisfies `trkH4_lamODE lam T`, with the new premise
`lam 0 = lam0` replacing the former inequality.  In particular
`trkH3Close_ExtNormInput` need not provide one constant uniform in `lam0`: its
`Cext` may depend on the fixed initial rate.  This makes the finite Gaussian factor
`∫ exp (-lam T * ‖v‖²) dv` available together with `trkH3_m6_fluxNorm_ext_bound` and
the `A`-norm estimate.  The closing assembly preserves this order and reconstructs the
old inequality only for its stronger helper lemmas.  No frozen headline claim changes.

## P9: phase regularity of the backward test (made by the chief)

`trkP3_Backward` and `trkP3_BackwardCore` have the new field `phase_reg`: for `s ∈ [0,t]`, `u s` is `C³` on `Phase`, with
derivatives of orders 1, 2, 3 bounded on `[0,t] × Phase` by one constant. This is what `IsC3b` of the Dynkin formula needs.
It is qualitative: no constant in a conclusion may depend on it.
`Core/Interface.lean` splits the proof of the backward core: `trkC_FlowSmooth` (flow for fixed noise), then
`trkC_FlowSmooth → trkP3_BackwardCore_of_RefData`.

## H3: restore the exterior exponential and restrict the centred identity

Projecting out the first exterior label leaves the factor
`exp (α * (u s (y 0) - mfun t))`, exactly the extra exponential of the TeX.  The
original `trkH3_m6_extProfile` omitted it.  Both that profile and the right side of
`trkH3_m6_extProfile_norm_le` now multiply their integrands by this factor.  Its bound
uses `|α| ≤ a²`, `|m_t| ≤ C a⁻²` from `trkA4_Ja_bound`, and the same bound on `u(s,z)`
from `trkC_backward_bound`; hence the factor is bounded by `e^{2C}`.  `Cext` is still
chosen after `φ` and before `b`.  The headline `trkH3All` does not mention the profile.

`trkH3Close_CentredIdentity` is now restricted to `trkP3_RefData` with `0 < T` and
`0 ≤ ν ≤ 1`, the only case consumed.  It is to be proved from `trkC_backward_repr`;
the centred mean and second-moment packages retain their previous statements.  This
repairs the exchangeability route rather than hiding the mismatch in the retained flux.

## P10: the error of H1 must be of first order in `q` (made by the chief)

`trkH1AllTime` has the error `ν Δ_v w / w + (q/2)|∇_v log w|²`. For `w = exp(q λ 𝔥_k) 𝒲_k` this is of order `q³ λ² |v|²`, while
`λ' = -64 λ²` gives only `-64 q λ² |v|²`. As `q = q_N` grows with `N`, `trkH1AllTime` cannot give `trkH4_Yineq`.
The TeX conjugates the Laplacian with the weight; the error is then at most `6 q λ² |v|²`. This is `trkH1SharpTime`
(`H1Sharp/Interface.lean`). It is an additional statement: `trkH1AllTime` stays and no headline claim changes.

H1 also needs a `C²` weight and a Lipschitz drift, whereas `g_a` and `A` are singular at `0`. `H4/Close/Defs.lean` changes them below
`N^{-4}/2`, where the stopped densities vanish, as the TeX does.
