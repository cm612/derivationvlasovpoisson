# Deviation log

## D1 — Smoothness exponent and non-vacuity

- **Paper:** `χ` is smooth and non-increasing (389–390); profiles are uniformly
  Schwartz (106–120).
- **Lean before correction:** used `ContDiff ℝ ⊤`, which is real-analytic in
  this Mathlib version, for `SmoothCutoff` and `UniformSchwartz`.
- **Lean now:** uses `ContDiff ℝ (⊤ : ℕ∞)` at Prelude.lean:224 and
  Profile.lean:162,252,262. `standardCutoff x = smoothTransition (2 - x)` proves
  `exists_smoothCutoff`; `exists_baseProfile` and `exists_strongProfile` record
  the local-time example of TeX 122–126 as separate open nodes.
- **Effect:** correction of the definition to the paper's intended generality,
  not a weakening. All other hypothesis structures were checked for elements;
  constructive witnesses were added for the Vlasov, propagator, centring,
  Schatten, covariance and second-chaos predicates as appropriate.

## D2 — Local profile existence is restricted to `1 < α ≤ 2`

- **Before:** `exists_baseProfile`, `exists_strongProfile` and `exists_flatProfile` accepted any `IsRieszExponent α`, asserting local existence for all `1 < α < 3`.
- **Review:** for `α > 2` the field loses `α - 2` derivatives and no suitable local smooth-space theory is available here.
- **Now:** all three existence statements require `1 < α ≤ 2`. `exists_baseProfile` is derived from `exists_strongProfile` via `StrongProfile.toBaseProfile`; only the strong and flat examples remain open proof nodes.
- **Effect:** no headline theorem loses any case, since every use lies in the restricted range.

## D3 — Gate 2b part 1 support corrections (2b1-fix 1–5)

- **Backward tests:** `pathLoss_eq_field` and `pathLoss_eq_field_truncated_p32` now require `IsBackwardTest`, with the actual adjoint equation rather than only a one-time `C_b^1` bound. Added the zero witness and the separate open terminal-value existence node. The `N=1`, `a t = λt` counterexample is preserved in `harness/blueprint/SignCounterexamples.lean`.
- **Constants order:** the truncated field estimate now chooses `M` then `C` before `ref` and `W`. `centredBump_tubeCbNorm_le_uniform` and `gridCentredBumps_tubeCbNorm_le` choose the constant before `m`; `exists_gridCentredBumps` chooses one family `Cj` before `m`.
- **Affinity:** `fixedEventProbability_le_exp_mul_affinity` now has both probability-measure instances, preventing an infinite affinity from totalizing to zero on the larger side. `theorem_fixed_affinity_modulus` uses `IsFiniteFixedDatum 1` as permitted by the review.
- **Cube approximation:** the third-derivative hypothesis has the required factor `N`, the good-point matrix `B'` is linked to the centre matrix `B`, and the conclusion includes the maximizer position within the paper's error scale; positive-definiteness of `B` makes that maximizer meaningful.
- **Heartbeat scope:** the global `maxHeartbeats 800000` was removed from `Information/Posterior.lean`; the option is local to `measureAffinity_withDensity` and `posteriorPointwiseAffinity_aemeasurable` only.
- **Authority:** changes implement the chief's 2026-12-24 11:55 UTC review, not independent statement redesign. Frozen headline statements B12–B15 were not changed.

### D4 (orchestrator): `local_quadratic_cube_approximation` needs a spectral lower bound

Added `matrixLoewnerLE (c • 1) B` and `C_q` chosen after `c`. Without it the clause on the position of the maximum is false for `B → 0`.

## D5 — Gate 2b part 2 variant-flow correction (2b2-fix 1)

- **Before:** `IsVariantRieszParticleFlow` required collision-freeness even for a positive cutoff, although the force vanishes near collisions and no such global flow exists in general.
- **Now:** at `ρ = 0` it is definitionally `IsRieszParticleFlow`; otherwise it is `IsRegularVariantFlow`, with the initial condition, measurability, differential equation and group law on every configuration and global Lebesgue preservation, with no collision clause.
- **Non-vacuity:** `exists_regularVariantFlow` constructs the positive-cutoff flow from a global Lipschitz estimate for the kernel and Part A's Lipschitz/Liouville theory. `exists_variantRieszParticleFlow` handles both nonnegative regimes, using `ProofsB.exists_rieszData` at zero cutoff.
- **Authority:** implements the chief's 2026-12-24 12:21 UTC review. The three B18 headline statements are unchanged.

## 2026-12-24: correction of `fixedEventProbability_le_exp_mul_affinity`
Added the hypothesis `hq_meas` (measurability of the reference product density). Without it the statement is false in general: `withDensity` of a non-measurable positive function is the measure of a measurable minorant and can vanish. All intended uses (finite regularity and smooth data) satisfy it by `contDiff_time`. The theorem moved from `Information/Fixed.lean` to `ProofsB/FixedAffinity.lean`, same name and namespace.

## 2026-12-25: S10 r=1 single-proof module-size exception
`ProofsB/S10/R1/R1Moment02.lean` is 489 lines because it contains the single declaration `R1MomentInput_proved`. Its proof and statement were not shortened or changed during integration; the other new S10 r=1 modules are below 450 lines. There are no heartbeat overrides.

## 2026-12-25: S11 single-declaration module-size exceptions
`ProofsB/S11Inputs.lean` is 500 lines for the single `S11Input` structure, and `ProofsB/S11PairCore01.lean` is 710 lines for `transcost_pair_eventually`. Their statements and proofs were preserved; other deterministic S11 modules were split at checked declaration boundaries where practical. The auxiliary `m1_weighted` field was corrected to require `Measurable ζ`, with the two deterministic bare-centre calls updated accordingly. There are no heartbeat overrides.

## 2026-12-25: S5 explicit transition single-proof module-size exception
`ProofsB/S5/ForceDeriv/S5ForceDerivTransitionExplicit.lean` is 721 lines. Its substantive declaration `predictionQLineDeriv_norm_le_transition_explicit` preserves the long production transition estimate with the cutoff constants fixed explicitly; splitting its internal estimates would require restructuring the proof rather than a declaration-boundary split. The other explicit-C1 modules are below 450 lines. The only heartbeat override is declaration-local 790000.

## 2026-12-25: E4 gradient-modulus single-proof module-size exception
`ProofsB/E4Free/E4FreeTimeGrad.lean` is 703 lines and contains the single theorem `qKernel_gradNorm_time_le`. It preserves the reviewed proof verbatim because there is no internal declaration boundary at which to split it without restructuring. The other thirteen salvaged E4 support modules are below 450 lines. Heartbeat overrides remain declaration-local and below 800000.

## 2026-12-26: L4 dyadic-chaining single-proof module-size exception
`ProofsB/E4TruncSup/L4Sup.lean` is 486 lines and contains the single theorem `dyadic_terminal_sup_lintegral_sq_le`. It preserves the reviewed L4 chaining proof verbatim; shortening below 450 lines would require restructuring internal estimates rather than a declaration-boundary split. `L4Core.lean`, `L4Chain.lean`, `Defs.lean` and `Assembly.lean` are below 450 lines. There are no heartbeat overrides.

## 2026-12-26: discarded-transport chaining single-proof module-size exception
`ProofsB/E4Disc/ChainingOscSq.lean` is 583 lines and contains `weighted_dyadOsc_sq_le` together with its small `min_sqrt_div_mono` helper. The long proof was preserved verbatim rather than restructured during integration. The other eighteen discarded-transport dependency/final modules are below 450 lines, split at checked declaration and namespace boundaries. `TransportBound.lean` has declaration-local `maxHeartbeats 750000`; there are no file-wide heartbeat overrides.

## 2026-12-26: sharp free-reference single-proof module-size exception
`ProofsB/S5/Sharp/SharpFreeReference.lean` is 475 lines and contains `norm_fderiv_independentPath_sub_freeFlow_le_sharp` with two small phase-norm helpers. Its long proof was preserved verbatim rather than restructured during integration; the other six sharp-initial modules are below 450 lines. The only heartbeat override is declaration-local `maxHeartbeats 600000`.

## 2026-12-26: physical fourth-moment single-proof module-size exception
`ProofsB/M2FourthPair/PhysIncrement.lean` is 561 lines and contains `truncatedQuadraticFourthMomentIncrement_proved`. The long physical increment proof was preserved verbatim; its compatibility predicate was moved to `PhysIncrementPredicate.lean`. All other fourth-moment modules, including the declaration-boundary splits `PairMomentsCore/Fourth` and `RowBoundsCore/Aux`, are below 450 lines. Heartbeat overrides remain declaration-local and below 800000.

## 2026-12-30: definitions and headline statements in separate files (orchestrator)
To insert proofs which themselves use the definitions, six files were split without any change of a statement: `Setting/Profile`, `Estimates/Mid`, `Estimates/Micro`, `Information/Fixed`, `Information/ShortDense`, `Information/VariantPower`. The definitions and elementary lemmas are now in the file with suffix `Defs`, the headline theorems in the old file, which imports the proof. Proof files import only the `Defs` files. Check: all declarations outside `ProofsB` have the same text as at `be115988`, except for the proofs inserted.

## 2026-12-30: conventions not respected in files of the dots (cleanup list, no effect on correctness)
69 files of dot W2, 48 of dot P and 23 of dot W1 use `maxHeartbeats` above 800000 (at most 1600000); nearly all files of dot P set `maxHeartbeats` and `backward.isDefEq.respectTransparency` for the whole file.

## 2026-12-30 16:10 UTC: integration of all teams; full build and axiom audit; 11 statements proved with `sorry`
Merged: main team, Team B (to c4b09422), Team C (to 075d3e8b), dots W1, W2, P. The proofs staged by Team C for `theorem_process`, `theorem_main_tv`, `theorem_main_contiguity`, `theorem_main_dichotomy`, the time-shift remarks and the necessity statement are inserted in `Main/TheoremProcess.lean` and `Main/TheoremMain.lean`; statements unchanged.
- Build: root and the 631 modules which it does not reach, 25357 jobs, no failure.
- Audit over all 3400 modules: no declared axiom; only `propext`, `Classical.choice`, `Quot.sound`. The 3717 declarations outside `ProofsB` of the previous version of `main` are present with the same text.
- Direct `sorry` (11): `lemma_sign`, `lemma_mid`, `lemma_micro_symbol`, `lemma_micro_coulomb`, `lemma_micro_subcritical`, `exactCoulomb_leading_limits`, `theorem_soft`, `corollary_zero_{contiguity,overlap,process,tv}`.
- These depend on them (13): `theorem_main` and its three parts, `theorem_process`, `theorem_overlap`, `remark_timeShift` and its four parts, `corollary_zero`, `corollary_zero_subcritical`. The first eleven use only `lemma_micro_subcritical`.
- The axiom audit must be run in parts: one Lean process cannot map all modules (`vm.max_map_count`).

## 2026-12-30 16:45 UTC: definition of the second path in `exactCoulomb_leading_limits` corrected (orchestrator)
`exactCoulombLeadingSecondPath` (ProofsB/ExactCoulombLeadingLimits.lean) evaluates the kernels `Pkernel N 0 t` at `t = u / ℓ_N`, `u ≤ M`. For the finitely many small `N` with `M / ℓ_N > T0` these times are outside `[0,T0]`, where the structure `ExactCoulombOperators` says nothing; for a non-measurable choice there the path is not measurable in `Z`, and `TendstoInDistribution`, which requires measurability for every `N`, is false. The definition now returns the zero path unless `0 < ℓ_N` and `M / ℓ_N ≤ T0`, exactly as `softSecondPathWithin` in `theorem_soft`. The condition depends on `N` only and holds for all large `N`; the mathematical content is unchanged. The text of the theorem and of its conclusion is unchanged.

## 2026-12-30 17:13 UTC — lemma_mid and exactCoulomb_leading_limits closed; 9 statements with a direct sorry

- `lemma_mid` (Team C, `ProofsB/M3`) is installed in `Estimates/Mid.lean`.
- `exactCoulomb_leading_limits` (TeX 3367–3369) is proved: folder `ProofsB/Lead` (133 files). The definitions moved to `ProofsB/ExactCoulombLeadingDefs.lean`, unchanged apart from the corrected second path (entry above). Route: splitting of the regularised generator with a uniform horizon, Hilbert–Schmidt limits of the kernels, characteristic-function CLT for degenerate pair sums, fourth-moment moduli, joint tightness.
- First lemmas for `corollary_zero` (`ProofsB/Zero`): smooth envelope, propagation of flatness with flow derivatives of every order, total-variation coupling, conditional reduction.
- Team B: three S11 regularity fields (`ProofsB/S11/Fields`) merged.
- Checks: full build (25773 jobs) exit 0; axiom audit of all 3608 modules in 24 parts: no declared or non-standard axiom; direct sorry in lemma_sign, lemma_micro_symbol, lemma_micro_subcritical, lemma_micro_coulomb, theorem_soft and the four corollary_zero nodes; 23 declarations depend on them. All 3718 declarations outside `ProofsB` have their text unchanged against 8c02c360.

## 2026-12-30 — the two conclusion definitions of theorem_soft moved (orchestrator)

`SoftProcessLimitConclusion` and `SoftTheoremConclusion` moved, with the same text, from `Soft/TheoremSoft.lean` to the new `Soft/Conclusion.lean`, which `TheoremSoft` imports. Reason: the proof (`ProofsB/SoftReverse/SfcFinal.lean`, `sfc_theorem_soft_of_dynamics`) needs them, and `TheoremSoft` will import that proof. The frozen statement of `theorem_soft` is unchanged (comparison script: 3718 declarations outside `ProofsB` unchanged). theorem_soft now depends on one open statement, `SfcDynamics`; plan in `harness/PLAN-SOFT-DYN.md`.

## 2026-12-30 22:28 UTC — `theorem_soft` proved; 8 statements with a direct sorry

`Soft/TheoremSoft.lean` now takes its proof from `ProofsB/SoftReverse`: `sfc_theorem_soft_of_dynamics` (SfcFinal) reduces the theorem to `SfcDynamics`, and `sdz_dynamics` (SdzFinal) proves `SfcDynamics` without hypotheses. The statement is unchanged; the docstrings no longer call it open.
Inputs of `sdz_dynamics`: uniform L² bound of the likelihood error on [0,T] (Sds*, Sde7*), its measurability in time (Sdme*), the forward estimates (Sdwf*, Sdwr*), absence of early stopping and tails (Sdsb*, Sdvd*), comparison of the regularised with the limiting profile (Sdpg*).
Open: `lemma_sign`, `lemma_micro_subcritical` (only α ≥ 9-√51), `lemma_micro_coulomb`, `lemma_micro_symbol`, `corollary_zero_{tv,contiguity,process,overlap}`.

## 2026-12-31: mixture time-square single-proof module-size exception
`ProofsB/S3/MixGoodTime.lean` is 535 lines and contains the single long proof `mix_time_sq_fixed`. The reviewed proof is preserved verbatim rather than restructured during integration; the other 31 `MixGood*` modules are below 450 lines. Heartbeat overrides in the package are declaration-local and at most 700000.

## 2026-12-31: positive-profile score single-proof module-size exceptions
Three modules in the 68-module `M7ScoreFinal` dependency closure exceed 450 lines: `ProofsB/M7Score/Pair/S11PairCore01.lean` (737 lines, single theorem `m7sc_transcost_pair_eventually`), `ProofsB/M6Uniform/M6RowBackgroundUniform.lean` (562 lines after relocating the package and moving its helper to the 69-line `M6RowBackgroundUniformCore.lean`; the main proof is unchanged), and `ProofsB/M7RowFibre/S11/Weighted/WeightedLintegral.lean` (453 lines, `m7rf_lintegral_fiberGoodSingle_kernel_le`). The other closure modules are below 450 lines. Heartbeat overrides are declaration-local and below 800000.

## 2026-12-31: recovered CutM1 single-proof module-size exceptions
The recovered `CutM1` analytic chain keeps four files above 450 lines verbatim to avoid restructuring reviewed proofs: `SymbolGrowth.lean` (702), `VarMeas.lean` (597), `CrudeCoord.lean` (464), and `CrudeVel.lean` (454). All other modules in the 74-file `CutAssemblyM6.WiringAll` runtime closure are below 450 lines. Heartbeat overrides are declaration-local and below 800000.

## 2026-12-31 07:03 UTC — general symbols for a flat profile; `eq:maxwell` without hypothesis (orchestrator)

The profile of the section on Maxwellian velocities has a score which grows linearly in v, so that the proof of `lemma_micro_symbol` (bounded score) does not apply. Route: replace f by its mixtures with a positive envelope of weight N⁻², and the symbol a by its truncation at a radius which grows slower than every power of N; the truncated symbol has the bounds of the score of the mixture.
- `CutTrial.regime` (`Cut/CutMicroRows`): a mixture trial has as symbol the score of its law, or, for α = 2, any family with `CutSmallSymbol`. The shell kernel of a mixture trial is `cut_mix_q` (`Cut/MixSymbolKernel`), the separate centring of the bare kernel; for the score it is `shellSymmetrisedKernel` (`cut_mix_q_score`). The subcritical outer range keeps the score.
- `PolySymbol/Psj*` (flatness, truncation, comparison of the product laws, cost of the centring, transfer, assembly) and `PolySymbol/Pse*` (Team E: one radius for all shells, removal of the truncation).
- `micro_symbol_flat`, `maxwell_layer`, `maxwell_layer_convergence` in `Variants/MaxwellLayer.lean`. No frozen statement is changed.

## 2026-12-31 07:28 UTC — last audit of the statements; release files (orchestrator)

An independent reading of the new statements and of the README found no defect in them and three omissions, now settled:
- `corollary_short` assumes convergence for both reference laws. New: `corollary_short_choice`, for one of them. The two laws are asymptotically equal in total variation, uniformly on [0,T] (`ProofsB/InfoGram/ShortReference.lean`: W is cut to a ball, second moment on the ball).
- The assertion of `theo:fixed` at a prescribed time (TeX 2506–2508) had the averaged bound as a hypothesis (`theorem_fixed_dyadic`). New: `theorem_fixed_prescribed`, without it.
- The last clause of `lemma_micro_symbol` (locality in time) has no content. The README says that this sentence is not formalised.
Comments which called proved theorems open are corrected. Release files: `Challenge.lean` (52 statements), `README.md`, `scripts/audit.sh` (words, Challenge, comparison, axioms, scan of all compiled modules).
