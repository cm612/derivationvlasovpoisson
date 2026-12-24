# F-SETTING: self-audit of the setting and the headline (gates F-S1, F-S2; Level 0 / Level 1 library)

Files (all under `coulomb-below-two-thirds/lean/ChaosF/`, library `ChaosF`, package `below_two_thirds`):
`Setting/Basic.lean`, `Setting/Law.lean`, `Setting/Sanity.lean` (proved), `Final/Statement.lean` (4 headline theorems, `sorry`),
`Final/Extras.lean` (3 more statements, `sorry`), `Level0/{Tools,FiniteLemmasA,FiniteLemmasB}.lean`, `Level1/{Shells,Covers,LocalAction,Weights,Markers,Occupation}.lean`
(verbatim from `harness/blueprint/lean/Level{0,1}.lean`; namespaces `PartF.Level0`, `PartF.Level1` unchanged; the `#check`
name lists at the end of the blueprint files are not copied).  `lake build ChaosF` succeeds, only `sorry` / linter warnings.

Counts: Level0 19 theorems (12 sorry, 7 proved); Level1 40 theorems (20 sorry, 20 proved) + 3 defs; `Final/Statement.lean` 5 theorems
(4 sorry: `main_result`, `main_chaos`, `main_trajectories`, `main_thermal`; 1 proved `exponent_899685`); `Setting/Sanity.lean`
4 proved theorems (`coreForce_zero`, `coreForce_eq_kernel`, `coreForce_neg`, `exists_cutoff`, `betaRange_nonempty`) and
`ChaosData.toRepulsive` proved in `Setting/Basic.lean`.

## 1. Reuse

From Part A (`CoulombCutoff`): `Pos`, `Phase`, `Config`, `coulombKernel`, `particleForce`, `particleField`, `selfField`, `productLaw`.
From Part D (`RepulsiveChaos`, re-exported by `export` in `ChaosF`): `charge`, `DistinctPositions`, `E` (= `selfField 1 f`), `score`
(= `-grad_v log f`), `paddedWindow`, `productLaw`, `marginal`, `referenceDensity`, `ReferenceFlow`, `RepulsiveData`.
New: `eta`, `sigmaStar`, `BetaRange`, `coreRadius`, `likelihoodScale`, `Cutoff`, `coreProfile`, `coreForce`, `newtonForce`,
`newtonField`, `IsEntireTrajectory`, `goodInitial`, `particleFlow`, `ChaosData`, `ThermalData`, `particleLaw`, `particleDensity`,
`likelihood`, `likelihoodBad`, `DensityVersion`, `MainConclusion`, `encounterPairs`, `TrajectoryGood`, `TrajectoryConclusion`.

## 2. Table TeX / Lean

| TeX | content | Lean | comment |
|---|---|---|---|
| eq:core L72 | `7/10 <= beta <= 739/1000` | `BetaRange` | closed interval, as TeX |
| | `eta = 10^-6`, `sigma_* = eta` | `eta`, `sigmaStar` (`:= eta`) | |
| | `eps = N^-beta`, `q = 1/N` | `coreRadius β N`, `particleForce` (`(N:ℝ)⁻¹ • ∑`) | `q` is inside Part A's `particleForce` |
| L64 | `zeta` smooth, non-increasing, values in `[0,1]`, `1` on `[0,3/4]`, `0` on `[1,inf)` | `Cutoff ζ` (5 fields) | smoothness `ContDiffOn ℝ ∞ ζ (Ici 0)` (the `(⊤:ℕ∞)` smoothness, not analytic); `exists_cutoff` proved |
| | `g(r) = zeta r^(1-sigma_*) + (1-zeta) r^-2` | `coreProfile ζ r` | `rpow`, meant for `r > 0` |
| | `K_eps(x) = eps^-2 g(|x|/eps) x/|x|`, `K_eps(0)=0` | `coreForce ζ ε x` | `K_eps = K` outside `B_eps`: `coreForce_eq_kernel` (proved); oddness `coreForce_neg` (proved) |
| eq:newton L90 | `Xdot = V`, `Vdot_i = q sum_{j != i} K_eps(X_i - X_j)` | `newtonField ζ β` (= `particleField`) | |
| L394-408 | flow exists, unique off a null set, volume preserving, version `F_N(t,Z(t)) = f_0^{⊗N}(Z(0))` | `goodInitial`, `particleFlow`, `DensityVersion` | the good set is the set of data with an entire collision-free solution; identity off it; uniqueness on it is a theorem (local Lipschitz away from coinciding positions), conullity + measure preservation are part of `DensityVersion`/proved in F-L1 |
| eq:vp L100 | `partial_t f + v.grad_x f + E.grad_v f = 0`, `E = K*rho` uncut | `ChaosData.equation` (`fderiv ... (1,(v,E f t x)) = 0`), `E` | same as D |
| eq:data | positive, smooth, on a neighbourhood of `[0,T]` | `ChaosData.positive`, `.smooth` (`C^∞` jointly) on `paddedWindow T pad` | `pad` = the time neighbourhood; `smooth` is `C^∞` as the paper; `ChaosData.toRepulsive` (proved) gives D's `RepulsiveData` (`C^4`) |
| | probability density | `.probability` (integrable, `∫ = 1`) | |
| | `|D_z^j f| <= C0 e^{-c0(|x|+|v|)}`, `j <= 3` | `.density_derivatives` (`iteratedFDeriv`, operator norm) | |
| | `|D_x^j E| + |D_z^j grad_v log f| <= C0` | `.field_score_derivatives` (`score = -grad_v log f`, sign irrelevant) | sum of the two norms, `j <= 3`; norm on multilinear maps is the operator norm: only constants change |
| L124 | `F_N(0) = G_0` | `particleLaw ζ β f 0 = productLaw f 0 N` (flow at `0` is the identity on the good set) | |
| L117 | `F_N(t)` density of `Z(t)`; `G_t = f_t^{⊗N}` | `particleLaw`, `particleDensity`, `productLaw f t N`, `referenceDensity` | |
| L119 | `p = N^{100315 eta}` | `likelihoodScale N = N^(100315*eta)`; `exponent_899685`: `1 - 100315 eta = 0.899685` | |
| L119 | `Lambda_t = log(F_N/G_t)(Z(t))` | `likelihood ζ β f t Z0` | `0` off the good set (a null set) |
| I:result 1 | `P(sup_{[0,T]} |Lambda| > C p) <= C e^{-cp}` | `productLaw f 0 N (likelihoodBad ..) <= ofReal (C * exp (-c * p))` | `sup > a` iff `∃ t, |Lambda_t| > a`: no `sSup`; outer measure |
| I:result 2 | `sup_t H(F_N(t)|G_t) <= C p` | `klDiv (particleLaw t) (productLaw f t N) <= ofReal (C p)` for `t ∈ [0,T]` | `ℝ≥0∞`: finiteness is part of the claim; `H = ∫ F log(F/G)` is `klDiv` for probability measures; NOT divided by `N` (D divides, F does not) |
| I:result 3 | `sup_t ||F_N^(m) - f_t^{⊗m}||_TV <= C sqrt(m p/N)`, `1<=m<=N` | `tvDist (marginal ..) (productLaw f t m) / 2 <= C * sqrt (m p / N)` | `tvDist` = `L^1` distance (Mathlib), TV = half |
| | `c, C` depend only on `beta, zeta, T`, neighbourhood, `C0, c0` | `∀ ζ β T pad C₀ c₀, ∃ C c, ∀ f, ChaosData .. → ∀ N ≥ 2, ..` | quantifier order checked; `N >= 2` |
| L141-152 | chaos for `m = o(N^0.899685)` | `main_chaos` | `m : ℕ → ℕ`, hypothesis `m N / N^0.899685 → 0`; conclusion `∀ ε>0 ∃ N₀ ∀ N ≥ N₀ ∀ t ∈ [0,T], TV <= ε`; `f` fixed |
| L174-191 | `(1/N) sum sup |Z_i - Zbar_i| <= C N^{-1/3}`, `#C(r) <= C N^2 max(r,eps)^2`, probability `>= 1 - C e^{-cp}` | `TrajectoryGood`, `TrajectoryConclusion`, `main_trajectories` | `sup` replaced by a bound family `s i` (no `sSup`); `Zbar_i(t) = φ t 0 (Z_i)` with `φ` any `ReferenceFlow` (exists: `RepulsiveChaos.referenceFlow_exists` applied to `ChaosData.toRepulsive`; unique: `reference_local_unique`); sup-norm on `ℝ³×ℝ³` instead of Euclidean (constant changes only); `#C(r)` counts `i<j` with `∃ t ∈ [0,T], |X_i - X_j| <= r` (TeX: `min_t <= r`, same on continuous paths) |
| I:thermal L11717 | `A^b = -grad_v log f - gamma v` bounded with `j <= 3` derivatives | `ThermalData γ` (`field_derivatives`, `thermal_score_derivatives`), `main_thermal` | the bound on `E` of eq:data is kept as the paper; conclusion = `MainConclusion ∧ TrajectoryConclusion`; Remark rem:tail is the same hypothesis |

## 3. Junk-value checks

* `x = 0`: `coreForce _ _ 0 = 0` (the paper's convention; `coreForce_zero`). `coreProfile` is only evaluated at `‖x‖/ε > 0`.  At `r = 0`, `rpow` gives `0^(1-η) = 0`, `0^(-2) = 0`: never used.
* `ε`: `ε = N^{-β} > 0` for `N >= 1`; theorems are for `N >= 2`.  For `N = 0`: `0^{-β} = 0`, `Config 0` is a point; excluded by `2 ≤ N`.  `N = 1`: no pairs, `p = 1`, the statement is true but not claimed (paper: `N >= 2`).
* `log` of non-positive: `score` uses `log (f t (x,v))` with `f > 0` on the window (`ChaosData.positive`); `likelihood` takes `log (particleDensity ..)` at `Φ_t Z` on the good set, `particleDensity = ∏ f 0 (...) > 0`, and `log (referenceDensity f t ..) = ∑ log f t > 0`-argument for `t ∈ [0,T]` inside the window; outside the good set `likelihood = 0` (null set).  `likelihoodBad` only looks at `t ∈ [0,T]`.
* `klDiv`: Mathlib's `klDiv μ ν = ⊤` unless `μ ≪ ν` and the log-likelihood ratio is integrable; the claim `klDiv .. <= ofReal (C p)` therefore contains absolute continuity and integrability.  No `toReal` of a possibly infinite value in the statements.
* Bochner integrals: (a) `E f t x = ∫ rho_t(y) K(x - y) dy`: non-integrable would give `0`; under `ChaosData` (`|f| <= C e^{-c(|x|+|v|)}`) `rho_t` is bounded and exponentially decaying and `|y|^-2` is locally integrable, so the integral exists (to be proved in F-S2 together with the existence of `φ`; D has it).  (b) `∫ f t z = 1` comes with `Integrable`.  (c) `spatialDensity` same.  (d) No integral in the conclusions apart from `klDiv`/`tvDist` (defined through measures).
* `Measure.map` of a non-a.e.-measurable map is `0`: `particleLaw` is a law only through `DensityVersion` (probability measure for all `t`), which is the first conjunct of `MainConclusion`; this is the only place that pushes forward.
* `sSup`/`iSup`: none in the headline.  The `iSup` of `markerW` (Level 1) is over a bounded family (docstring).
* Measures of non-measurable sets: `productLaw f 0 N (likelihoodBad ..)` and `(.. {Z | ¬ TrajectoryGood ..})` are outer measures: the claim is at least as strong as the measurable one.  A measurable version of `likelihoodBad` is a separate lemma (D has `likelihood_stop_removed`).
* `goodInitial` conull and `particleFlow = id` off it: `DensityVersion (3)` forces `particleLaw t (goodInitialᶜ) = 0` (the density vanishes off the good set) while for `Z ∉ good`, `particleFlow t Z = Z ∉ good`, hence `productLaw f 0 N goodInitialᶜ = 0` (up to measurability): no junk mass.
* `Fin N` sums: `particleForce` sums over `univ.erase i`; pairs counted once with `i < j` in `encounterPairs`.
* `HasDerivAt` for `γ : ℝ → Config N` is independent of the norm on `Config N`; `‖·‖` in `TrajectoryGood` on `Phase` is the product (sup) norm, on `Pos` Euclidean.
* `main_chaos`: `marginal` needs `m N <= N` (hypothesis `hm`) and the proof is passed dependently; for `N < 2` nothing is claimed.
* `max r (coreRadius β N)` with `r >= 0` real; `(N:ℝ)^(-(1/3:ℝ))`: positive base.

## 4. The hypotheses are not contradictory

* `BetaRange` nonempty (`betaRange_nonempty`), `Cutoff` nonempty (`exists_cutoff`, `ζ r = smoothTransition (4 - 4 r)`).
* `ChaosData T pad C c f` is non-empty iff the example of the paper exists with `C^∞` regularity.  Part D proves `repulsive_example` (`Final/Example/*`, 7600 lines in total with the Flow files): a `RepulsiveData` (`C^4`) solution with `f 0 = exampleDensity = exp(-sqrt(1+|x|²+|v|²))/Z` on `[0,T]`, not stationary.  Two routes for `ChaosData`: (A) upgrade the `C^4` regularity of D's example to `C^∞` (the `Ladder`/`Jet`/`FlowJet` files fix the order `4`: induction on the order, estimate +1500 lines); (B) relax `ChaosData.smooth` to `ContDiffOn ℝ 4`: then `ChaosData = RepulsiveData` and non-vacuity is exactly `repulsive_example` (0 lines), and `main_result` becomes (formally) stronger than the paper's; this is correct only if no proof of Part F differentiates `f` more than 4 times jointly.  DECISION NEEDED from `main` (default now: `C^∞`, faithful to the paper).
* `ThermalData γ ...` non-empty: needs the example `exp(-sqrt(1+|x|²) - γ|v|²/2 + ψ)` (L11717-): NO counterpart in D/E; estimate 1800-2200 lines by the pattern of D `Final/Example` (the local classical solution and the bounds of `A^b`), after F-S4.
* `MainConclusion` is not trivially true or false: `productLaw f 0 N (likelihoodBad ..) <= C e^{-cp}` with `C p` large is the content; for `C` huge the three bounds hold trivially only if `C p >= ` the a priori entropy `N log(1/...)`, which grows with `N`: no.

## 5. Size estimates (lines of Lean, split declarations)

* F-S1 (core force): D `Infra/Flow/Core.lean` (376 lines, hard-wired to `coreForce ε σ`: bound `<= ε^-2`, continuity, secant Lipschitz bound, linear continuation `continuedForce`, inner/outer derivative, oddness) is generalised to the profile `g = ζ r^{1-σ} + (1-ζ) r^{-2}` by a record `RadialProfile` (positivity/continuity, `g r <= C min(r^{1-σ}, r^{-2})`, `g' ` bounds on `(0,∞)`).  New: smoothness of `coreProfile` on `(0,∞)` from `Cutoff`, comparability with `min`, Lipschitz of the continuation.  About 450 lines (matches `PLAN.md`); `coreForce_eq_kernel`/`neg` are done.
* F-S2 (datum, field, reference flow): `ChaosData.toRepulsive` makes D's `referenceFlow_exists` (`Infra/Flow/Reference.lean`, 377 lines) directly applicable: remaining `ThermalData` variant (D's proof only uses `E`, not the score bounds): about 50-150 lines, plus the integrability of `E` (D).
* F-L1 (flow, good set, density): D `Infra/Flow.lean` (166) + `Infra/Flow/{Defs,Regular,Tube,Good,Density}.lean` (1830 in all) with `coreForce ε σ`, `ε = N^{-2/3+δ}` hard-wired (81 occurrences of `coreForce`/`coreRadius` in the Flow files).  Generalise over `(Kε : Pos → Pos)` satisfying: continuous, bounded by `ε^-2`, odd, Lipschitz on `‖x‖ >= η` for each `η > 0` with the linear continuation of constant `<= C ε^-2 (η/ε)^{-σ}`.  The conull set is the same argument (`collisionTube_bound`: mesh `O(ϱ^-1)` times, probability `O(ϱ²)`).  Estimate 3050 lines by `PLAN.md`; with the generalisation `≈ 800` lines of changes in D-files copied to `ChaosF/Flow/` + 300 of new glue (the proof does not depend on `δ`, only on `ε = N^{-β}` and `σ < 1`).  Alternative: change D's files in place to take `Kε` as parameter (touches a complete part: not recommended).
* F-S4 (example, non-vacuity): see section 4: 0 (route B) / +1500 (route A) lines for `ChaosData`; +2000 for `ThermalData`.

## 6. Statements still to write (not in the setting yet; TeX lines)

1. Flux correction for the first marginal, `flux:eq`: L11504-11517 (`J_N`, `∫_0^T ||J_N||_1 <= C D`, `sup_t ||J_N||_1 <= C (D + p² M/N)`), proof L11518-11575; summary L183-191.
2. Core work `corework:bound`: L11466-11485 (`q ∫_0^T ∑_{i<j, r_ij <= ε} F_ij ω_ij dt <= C ε`, and the consequence for tests `A_t`).
3. Weak observables `weak:result`: L11575-11640 (`nu_N`, `J_{phi,t}`, `L_f phi`; error `C_phi p/N`).
4a. The signed effect of the flux: L11641-11667 (`|∫∫∫ J_N · grad_v phi| <= C_phi p²/N`).
4. Fluctuations `weak:clt`: L11669-11700 (finite-dimensional CLT).
5. Smoothness at the origin (remark): L208-231 (smooth core replacing `g` for `eps r < r_N = exp(-p^2)`, same estimates).
6. Obstruction `thm:tailbarrier`: L13164-13430 (Section 13; independent of Sections 1-12 except through the setting; and its thermal corollary).

Items 1-3 are written as Lean statements in `ChaosF/Final/Extras.lean` (`main_flux`, `main_core_work`, `main_weak`, each `sorry`);
the other items (4a, 4, 5, 6), the example L154-161, the tagged-particle bound L186-189 and the full content of `I:thermal` are stated since
2026-12-24 in `ChaosF/Final/Further.lean` and `ChaosF/Final/Barrier.lean`, over the generic objects of `ChaosF/Setting/General.lean` (any radial
repulsive force `K`; `rfl` lemmas show that nothing changes for `K_ε`).  Every statement of the paper which is not an intermediate one is now in Lean.
Notes on items 1-3:

* `main_flux`: `J_N` is an existential `L^1` field characterised by the weak representation through the two-particle marginal
  (`pairMarginal`, no `rnDeriv`), `E_N` is built from the first marginal with the uncut kernel and its integrability is part of the
  claim; the equation is the distributional one on `(0,T)×ℝ⁶` for `C^∞` compactly supported tests (derivative along `(1,(v,E_N))`);
  the two `L^1` bounds are `ℝ≥0∞`-lintegrals (no junk).  `D = N^{-1/3}`, `M = q/ε²`.
* `main_core_work`: `F_ij = q|K_ε(x_ij)|` as at L699; the display `q ∫ ∑ F_ij ω_ij <= Cε` is consistent (`∫ ∑ F ω ~ Nε`), and so is the
  consequence `q ∫ ∑ F_ij n_ij·ΔA` (the extra `q` is the weight of the observable `⟨ν_N, φ⟩ = q ∑ φ(Z_i) - ..`, whose derivative is
  `q ∑_{i<j} F_ij n_ij·(∇_vφ(Z_i) - ∇_vφ(Z_j))`; for `Λ` the weight is `F_ij` alone, with a different bound).  Both are stated as written, on the same event (`CoreWorkGood`).
* `main_weak`: test class `WeakTest T pad K φ` (the constants `C, c` depend on `φ` only through `K`); `L_f φ = D_0φ + E·∇_vφ - K*J_{φ,t}` from L11575-11582;
  `⟨ν_N(t),h⟩ = q ∑ h(Z_i) - ∫ h f_t`; the time integral is a Bochner integral of a bounded continuous function of `u` (no junk).
  `D_v²φ` is `iteratedFDeriv ℝ 2` in `v`; `|D_0 D_v²φ|` is the operator norm of the derivative of the Hessian along `(1,(v,0))`.

## 7. Deviations from the TeX (all deliberate)

1. `TV` is `tvDist/2` (Mathlib's `tvDist` is the `L^1` distance).
2. `H` is `klDiv` in `ℝ≥0∞` (not divided by `N`).
3. `sup` over `[0,T]` is expressed with `∃ t` / a family of bounds: no `sSup`.
4. Sup norm on `ℝ³×ℝ³` in `TrajectoryGood`, operator norm for `D^j`: only constants.
5. `ChaosData` assumes the bounds of `eq:data` on the whole padded window `(-pad, T+pad)` (the TeX leaves the time range of `eq:data` implicit; the constants may depend on the neighbourhood).
6. The Newton flow is defined on the good set (conull in the paper) and is the identity off it; `DensityVersion` contains the claim "volume preserving, `F_N(t,Z(t)) = f_0^{⊗N}(Z(0))`".
7. `N >= 2` (as TeX); the chaos corollary is stated for a fixed datum and for sequences `m(N)`.
8. Namespace of the Level files `PartF.Level0/1` (blueprint names kept).
