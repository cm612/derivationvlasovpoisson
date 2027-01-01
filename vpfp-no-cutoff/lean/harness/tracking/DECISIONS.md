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
