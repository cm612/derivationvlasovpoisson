# Phase 4 audit of the statements of Part A rev3 (auditor, 2026-12-23)

Scope: clause-by-clause comparison of `Coulomb-cutoff-rev3.tex` with `LongMainStatement`,
`VisitsStatement`, `FluctStatement` (= Regularity + Rate + Limit), `LogCorrectionStatement`,
`PathsStatement`, `trajectory_lower_bound`, `Remark2i/2ii/7/8/9`, `eq:manytests`, `eq:bias`, the data
criterion and examples, and every definition they use. Judged from the code (not docstrings).
Read-only; one scratch `lean` run (`#print axioms`, scratch dir) and no other command that changes the repository.
Not re-audited here: the internal displayed estimates of rev3 sections 3-5 (audited in rounds G11-G52 of
`REVIEW_FINDINGS.md`).

## Verdict

No WRONG finding. No hypothesis is unsatisfiable, no conclusion is trivialised by a junk value. Two new
MISSING items (non-vacuity packaging; Remark 2(ii) for general g_t), one new harmless DEVIATION (Remark 9
lower integral), the rest already recorded. `#print axioms` on the current oleans: `long_main_holds`,
`visits_holds`, `fluct_holds`, `log_correction_holds`, `paths_holds` use only
`propext, Classical.choice, Quot.sound`; `trajectory_lower_bound` additionally uses `sorryAx`
(the only sorry left in `CoulombCutoff/`: `trajectory_cluster_events`, `Long/S6Visits/Sharpness.lean:204`).

## Findings, worst first

### 1. WEAKER THAN PAPER (recorded: DEVLOG D20, REVIEW G1) - constants depend on the datum itself
Paper (L200-202, Remark 2(iii) L237-243): `C` depends on `T, beta, C_0, D, nu` and "the data in eq:data"
(and `c` in the extended range); constants "computable from the proof given the indicated bounds on the
datum and the classical solution on [-1,T+1]". Lean: `forall W n fin, IsLongDatum W n fin -> exists C, ...`
(Long/Statement.lean; same in Visits, FluctRate, Props 5/6, Remarks 2(ii), 7, 8, 9). `IsLongDatum` hides its
constants under `exists`, so `C` is not uniform over data with the same constants, and nothing says it is
computable. Not a falsity: it is the plain reading of "for each datum". Consequence: a later use that needs
uniformity over a family of data (e.g. Part B/C reusing Theorem 1 along a sequence of data) cannot use the
Lean theorem as it stands; it would need a constants-exposing variant `IsLongDatumWith C1..C6`.
Also: `c` is quantified before `C` even for `beta <= 67/120` (C may depend on `c` where the paper says it
does not; harmless since the first disjunct never uses `c`; D17).

### 2. MISSING (new) - no packaged non-vacuity theorem for the rev3 statements
Rev4 has `ShortMainNonVacuity` (Main.lean:52); rev3 has none. The pieces exist and the hypotheses of
`LongMainStatement`, `VisitsStatement` (take `G` = actual bound), `FluctStatement`, Props 5/6 are
jointly satisfiable for beta = 1/2 (first disjunct), every `omega` in {1,-1}:
`exists_isShortDatum` -> `IsShortDatum.isLongDatum` (W = fin, n = 4; Setting/Data.lean:171) ->
`exists_vpSolution_of_isShortDatum` (Infra/VP/NonVacuity.lean) -> `maxCutoffKernel_isCutoffKernel`
(C0 = 4) -> `exists_particleFlow` (Infra/Flow/Existence.lean:110) -> `exists_vlasovCharacteristic`
(Infra/VP/Characteristics.lean:519); Gaussian data: `gaussian_isLongDatum`; mollifier:
`exists_isMollifier`, `exists_mollifierConstant`; adjoint family: `exists_adjointFamily`.
Gaps: (a) the extended range (beta in (67/120, 14/25]) is satisfiable only through `remark2i_dispersion`
(small `T0` depending on the datum, `c = 1/2`); for large `T` the hypothesis `DispersionHyp` may be false
(caustics) - that is the paper's hypothesis, not a defect; (b) existence of a classical solution (in the
Lean class `IsClassicalVPSolution`) is proved only for `IsShortDatum` (exponential moments), not for
the full class `IsLongDatum` (polynomial decay n in (3,4], paper L513-515 cites Grass Thm 4.2.1, Horst);
so for such data the Lean theorems are conditional on an `f` whose existence is not formalised. No
inconsistency: `vp_bounds_long` and uniqueness (`VPLongUnique`) hold for every `f` of the class.
Suggested: one theorem `long_main_nonvacuous` (about 40 lines) chaining the lemmas above for
`beta = 1/2` and for `beta = 14/25, T = T0`.

### 3. STATUS (not a statement defect) - eq:lower rests on the last sorry
`trajectory_lower_bound` (eq:lower, L2135-2183) and `trajectory_constant_lower_bound` (the sentence of
Remark 2(i) L226-228, "cannot replace eta by o(eta)") depend on `trajectory_cluster_events`. Statement
faithful: `ck, N0` chosen after `omega, T, beta, C0, datum, k` and before `f, phi, N, Kepsilon, Phi`
(paper: "c_k, N large"); the event is `exists i, t in [0,T], (k-1)/(10 sqrt k) * eta < d(Z_i(t), Zbar_i(t))`,
probability `>= c_k N^k (eps^3 eta^3)^(k-1)` (exponent `1-(1+3beta)(k-1)/2` as in L2140). `C0` unrestricted
in `trajectory_lower_bound` (class empty for C0 < 2: vacuous, true); `4 <= C0` only in the constant version
(DEVLOG 2026-12-17). I checked that `t_k = eps/(eta sqrt k) <= T` for large N at beta >= 1/2 and that
`N^2 u <= N^{-1/4}` (`visitSharp_N2u_le`), so the quantifier order is consistent.

### 4. DEVIATION, HARMLESS (new; docstring of Remark9.lean only, not in DEVLOG/DECISIONS)
Remark 9 (L789-800): paper "expected W1". Lean `remark9_upper`/`remark9_lln`: `lintegral` (lower integral)
of `wasserstein1 (pathEmpirical ..) (vlasovPathLaw ..)` over `initialLaw`, without an AEMeasurable clause
(unlike Fluct, G4/G5). `Z0 |-> W1` is continuous (flow continuous in `Z0`), so the lower integral is the
expectation; the proof dominates by a measurable function. Fix if desired: add `AEMeasurable` of
`Z0 |-> wasserstein1 ..` to the statement or a lemma `measurable_wasserstein1_path`. `remark9_lower` is
pointwise (stronger than in expectation). Sup-product metric on `Phase` (docstring).

### 5. DEVIATION, HARMLESS (recorded: REVIEW G43; consistency checked)
`VisitsStatement`/`Remark8Statement`: order `forall G, exists h0, ... exists C`, so `C` may depend on `G`;
paper: `h0` depends only on `||grad E||_inf`, `C` "as in Theorem 1". Equivalent given uniqueness of `f`
(take `G` = actual bound). `h0` is uniform in all other parameters, as the paper's wording. Degenerate
intervals `a = b` are allowed (main term 0): consistent with the proof (monotone grid). `collisionRate`
is a Bochner integral over `[a,b] x R^9`: not junk by `collisionIntegrand_integrable` (the first-moment
worry for n in (3,4] was G6; time integration gives finiteness, `flux_finite`).
"number of particles entering a core is O_D(N^2 eps^2)" (L280): Lean states the pair count (stronger
by a factor 2 at most); `fewEntries_o_N` needs beta > 1/2 as the paper (D18); `visits_order_at_67_120`
gives `c1 N^{53/60} <= C_I <= c2 N^{53/60}` on a fixed interval.

### 6. DEVIATION, HARMLESS (recorded) - the rest, all checked against the code
* D1/D4: `f` classical on all of R (paper: [-1,T+1]); the class demands `E` bounded on `[-T,T] x R^3` for
  all `T`. Non-vacuous (item 2). `selfField` is a Bochner integral (junk 0 if not integrable) but the
  class equals the paper's: every `f` of the class satisfies `vp_bounds_long` (so rho bounded, the junk
  branch is never taken); `E = 0` is impossible for mass 1.
* D2: `tvDist` checked in Mathlib source (`Measure/TotalVariation/Defs.lean`): `(etvDist).toReal`, full
  `|mu-nu|(univ)` in [0,2], junk 0 only for non-finite measures; `marginalLaw` is a probability (`Phi t`
  continuous, first clause of the main statement forces `map = withDensity`), `productLaw` is finite.
* D3: outer measure; D6: `N >= 2` (bounded N trivial since C is chosen after D); D15: positivity of both
  densities replaces "+infinity" (both positive a.s.: `jointDensity Phi fin t (Phi t Z0) = prod fin(Z0 i)` by
  the group property; log junk 0 never decides); D19: every flow `Phi` (existence item 2).
* D16: `N^{o(1)}` as "for every sigma, C_sigma N^sigma". D21: `P` replaced by `Q` with an integral
  identity a.e. along every flow; `P` need not be Lipschitz or measurable, `R` is jointly measurable,
  `|Q|+R <= N^k` on [0,T]; cannot be trivialised: `R := N^k-|Q|` fails the `int R << p` clause, and
  `Q := R_cal` would force `|lambda| << p` through `P`. Props 5/6: `kappa in (0,1e-5)`, `A >= 1`,
  `N0(A,C1,C2)`, `C, c1, k` independent of `A, C1, C2`, `cR, CR` functions of `(B,C*,D)`: all as printed.
* D20-D24, `IsAdjointFamily` as hypothesis (existence `exists_adjointFamily`, uniqueness `adjoint_unique`),
  `H^{-r}` norm without the factor `(2 pi)^{-6}` (constant absorbed; docstring), `C^2_b` unit ball `Lambda`
  for `||phi||_{C_b^2}` in `eq:bias` (`bias_bound`, matches L334-337).
* Parameters/equality cases checked: `beta in [1/2,14/25]`; first disjunct `beta <= 67/120` (closed, as
  paper); `DispersionHyp` quantifies over every characteristic family (unique), `0 <= s < t <= T`, all
  `x,v,v'`: as eq:disp. `alpha_beta, b_beta, delta_beta, eta` agree with L175-178, L278; Remark 2(i) numbers
  proved exactly (`remark2i_values`: 2/9, 4/9; 53/240, 1057/2400; 11/50, 219/500; alpha = 1/9, 143/1200,
  31/250). `delta_beta > 0` on the range. `eq:occ` read with open balls, `L^{-5} <= r <= 2`, constants `C1, C2`.
* Fluct: junk (`fluctElement`, `linFluctElement`, `fluctPath`, Bochner `int x = 0`) excluded by the
  regularity conjunct and `IsGaussian.integrable_id` (Mathlib); `mu_Z` is unique by the `Tendsto` clause,
  so the covariance clause identifies it; `r > 3`, exponent `min(1,(r-3)/2)` as printed; `Cov` with
  `initialMeasure fin` (probability). `eq:adjoint` sign and the source `int K(y-x).grad_w b f` as printed.
* Data criterion (L146-165): `isLongDatum_of_decay_holder` has the paper's hypotheses (decay, `f^{1-d0}` in
  `L^1`, `f^s in C_b^{1,alpha}` for all s, alpha) and conclusion `W` with `n(1-d)`, `0<d<min(d0,1-3/n)`;
  `positive_isLongDatum` (W = f_in, L140-142), `gaussian_isLongDatum`.

## Paper claims with no Lean counterpart (item 6 of the brief)

| TeX | claim | status |
|---|---|---|
| L143-144 | the normalised `exp(-1/(1-|z|^2))` on `B_1` is a datum | MISSING, harmless (PLAN D9; W must be positive, so needs a Gaussian-type `W` and a proof of `(f/W)^s in C_b^{1,alpha}` near the boundary); Remark L762-765 ("zeros of high finite order") likewise |
| L230-236 | Remark 2(ii): entropy relative to a positive `g_t` at `L^1` distance `O(1/N)` in general | MISSING (new, small): `referenceDensity` and `long_deduction` (relative to `g`, G9/G39) are there; only the packaged statement `sup_t Ent(F_N(t) | g_t^{(x)N}) <~ N^{alpha+nu}` is absent; Lean has only `W = f_in` (`remark2ii_entropy`) and the moment version (`remark7_holds`, L766-775) |
| L237-243 | Remark 2(iii): constants computable from the datum and the solution on `[-1,T+1]` | MISSING (not formalisable as a statement; = finding 1) |
| L254-265 | "restart the comparison at the actual positions"; "laws on path space need not be absolutely continuous" | prose consequence / negative remark, no counterpart (harmless) |
| L403-465 | Ideas of the proof: log-ratio identity, Jabin-Wang exponential bound `E exp(c_T sup|lambda|) <= 1+C` (heuristic with citation), scale heuristics | heuristics, no counterpart (harmless) |
| L466-503 | "The question of removing the cutoff": identity `h_delta - h_eps = int int F_N^eps sum (F^delta-F^eps).grad_v U^delta`, existence of the uncut flow off collision diagonals, and the open estimate | exploratory; no counterpart (the open estimate is declared open); harmless |
| L96-102, L339-402 | motivation, literature | not mathematical claims |

Covered: Thm 1 (`long_main_holds`), Remark 2(i) (`remark2i_values`, `remark2i_dispersion`), Remark 2(ii)
(W = f_in), `eq:manytests` (`manytests_bound`, finite families: G45), Thm 3 + L280-283 consequences,
Thm 4 + "r > 3 necessary for a Dirac mass" (`dirac_notMem_hneg_of_le_three`), `eq:bias`, Props 5/6, Remarks
7/8/9 (L766-800), Lemmas disjoint/partners/omission/group (`Disjoint`, `Forest`, `Delete`, `Group`),
`eq:glz` (different route, recorded), `eq:occ` (`occupation_prob_le_of_bounds`), `eq:transfer`, `eq:flux`,
eq:lower (item 3), the data criterion and examples, `eq:g`/`eq:score` (`referenceDensity_bounds`).
