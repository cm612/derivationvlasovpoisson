# Final audit of Part C against the papers

Sources: `VPFP-rev1.tex` (L = line), `VPFP-occupation.tex` (O = line). Lean: `VPFPChaos/`, statements in `Setting/{Basic,Kernel,Noise,Particles,Limit,Forward,MainStatement,SecondaryStatements}.lean`.
State audited: commit `eb06704` plus working tree, 2026-12-23, no `sorry`/`axiom`/`opaque`/`native_decide` in `VPFPChaos/` (grep). `#print axioms` (run for this audit):
`vpfp_main`, `repulsive_iid_bound`, `repulsion_no_explosion`, `iid_bound_all` all depend on `[propext, Classical.choice, Quot.sound]` only.
Status codes: **P** proved, standard axioms; **P*** proved, with a recorded deviation (section 3); **OPEN**; **NF** not formalised (reason given).

**Addendum 2026-12-24.** Items 1 and 5 below are settled: `OccupationClaim` is proved, and so are Remark 3 (`remark3`, `remark3_forward`) and the forward
equation in the range `k = o(N^{1/3})` (`forward_range_part`). The theorem of `Challenge.lean` is `VPFPChaos.Remark3.all_claims`, with seven claims. The entries
"NF" for Remark 3 and for L172-176 in the tables are superseded. Still not formalised: smoothness for `t > 0`, computability of the constants.

## 0. Findings, serious first

No frozen statement was found false, vacuous or trivially satisfiable. No mathematical error was found in the TeX (about 30 identities and exponents re-derived, section 3C). What remains:

1. **OPEN.** `OccupationClaim` is not yet proved. Only `path_bound_part` is missing (`PathBoundStatement`, W2: `labels_bound_note`, `inner_bound_timeint`, `calA_bound_note`, block step). `all_frozen_of` takes it as the only hypothesis. `VPFPMainStatement`, `RepulsionNoExplosionPart`, `RepulsiveIIDBoundClaim` are proved unconditionally.
2. **Weaker than the TeX (forward equation).** `ForwardPart` quantifies over `IsForwardSol`: curves narrowly continuous on `[0,T]`, probability measures carried by `Ω^N`. The TeX (L976-985, L1017) also treats solutions "given a.e. in time" via their continuous representative, and never defines "probability solution of the forward equation". The Lean class is narrower for that sub-case. It is wider than "probability measures on 𝒪" (mass on the collision set allowed, no symmetry required). Recommendation: keep, and state the reading in the paper (or add the a.e. corollary).
3. **Weaker than the note (`OccupationPart`).** `ζ` is existentially quantified (`ζ ≤ ξ_N`, `P(ζ ≤ T) ≤ C q_N`, occupation `≤ C N^{2/3}`). In the note `ζ` is the stop of section 3 which also drives the path comparison, and the content is the shell bound `E∫⟨u⟩1_{r≤2h} ≲ h³` (O L58-165) and `sup_t E m(t) ≲ N²b²` (O L171). Neither is in the frozen statement. The shell bound is proved separately (`occ_shell`, `occStar_holds`), `E m ≲ N²b²` in `labels_bound_note`. Since 31 December `occupation_shell_claim` (`Endgame/OccupationShell.lean`) states the probability, shell, pair occupation and label bounds for one and the same `ζ` on the original probability space. The path comparison `PathBoundPart` keeps its own statement.
4. **Non-vacuity of `OccupationClaim` / `RepulsiveIIDBoundClaim` is external.** `PathBoundPart`, `EntropyRangePart`, `RepulsiveIIDBoundPart` quantify over solutions `f`. They are non-vacuous only because `LimitEquationPart` (existence) holds for the same `T`. This is proved (`limit_equation_part` for all `T ≤ T0`, and `T ≤ T0` in each claim), but not visible in the claims. Optional: add `∃ f E, IsProbSolution …` to `OccupationClaim`.
5. **Not formalised although stated in the TeX:** Remark 3 (L295-323, identification with a prescribed smooth solution; hence the intro sentence L172-176 "recovers the convergence assertion of [FW, Thm 1.3]"); smoothness for `t>0` (L286-294); "computable from the proof" (L117); the identity `E Λ_t = 𝒜/(4σ)` (only `≤`) and `E sup|Λ_t| ≲ N^{17/25}` (L921-923, unused afterwards); Remark 7 for general `β<1/3` (superseded by the note's endpoint); forward equation in the range `k=o(N^{1/3})` (follows from the same kernel argument but is neither in the note nor frozen).
6. **Measure junk (Mathlib).** In this Mathlib, `Measure.map f μ` for non-a.e.-measurable `f` is an arbitrary Dirac mass (not `0`). `particleLaw` and `onePathLaw` are genuine image laws only because `pathMap_aemeasurable` (all `W` Wiener, `μ` probability) and `onePath_aemeasurable` (under `OneField`, supplied by `solution_data` for every `IsProbSolution`) are proved. Both exist; nothing to do, but the frozen statements depend on them for their meaning.
7. TeX imprecisions (none fatal) are collected in 3C: the ones to fix in the paper are T1-T3, T5, T9, T11.

## 1. Table of results

TeX line / item | Lean | status
--- | --- | ---
**Intro, setting** | |
L81 eq:sde, 𝒪, `ξ_N`, maximal solution (L62-88) | `IsParticleSol`, `lifetime`, `lifetime_pos`, `lifetime_exit`, `exists_solution_of_lt_lifetime`, `isParticleSol_unique` (`Setting/{Particles,Sanity}`, `Infra/ODE`) | P
L69-80 `g`, torus Green function | `Interaction` (`Setting/Kernel`); existence `exists_torus_interaction` (`Infra/Torus/Coulomb`); oddness `K_neg` | P*
L91 eq:pde, probability solution, bounded field (L91-98) | `IsProbSolution`, `pdeOp`, `canonicalField` (`Setting/Limit`) | P*
L98-100 one-particle law `P` | `onePath`, `onePathLaw`, `onePathLawCem` | P*
L102-110 cemetery, `P_N`, `P_N^{(k)}`, TV, `H` | `CemPath`, `pathMap`, `particleLaw`, `firstMarginal`, `tvDist`, `klDiv` | P
**Theorem 1 (L111)** | `VPFPMainStatement`; `vpfp_main` (`Endgame/Final`) | P
- unique probability solution with bounded field, `T`, `C` | `LimitEquationPart` ← `limit_equation_part` (`Limit/EquationPart`) | P*
- "computable from the proof" (L117) | — | NF (not formalisable; `∃ T C`)
- eq:claim L121-126 | `IIDBoundPart` ← `iid_bound_part_of`, `iid_bound_all` | P*
- entropy case, eq:entr L127-132 | `EntropyCasePart` ← `entropy_case_part_of` (`Endgame/EntropyCase`) | P
- empirical measure L133 | `EmpiricalPart` ← `empirical_part_of` | P
- forward equation L135-137 | `ForwardPart` ← `forward_part_of` (`Forward/Part`), `forward_contraction`, `forward_dominate` | P*
**Remark 2 (L142)** | |
- `ξ_N=∞` a.s. for repulsion | `RepulsionNoExplosionPart` ← `repulsion_no_explosion` (`Stops/Repulsion`) | P
- surviving subprobability / arbitrary paths; conditioning changes law by `≤ 2P(ξ_N≤T)` | — | NF (remark, trivial)
- no a.s. global existence for attraction | — | NF (non-claim)
**L152-187 previous results** | only L172-176 asserts a theorem (recovers [FW, Thm 1.3]) | NF (needs Remark 3 and [FW])
**L189-223 two distances** | |
- weight `e^{c'/(Nr)}` not locally integrable (L191) | — | NF (motivation)
- loss in adding a particle on set of volume `O(N^{-2})` (L195, proof L432-451) | `flux_bound` (`Hierarchy/Flux`, `FluxGeom`, `FluxKernel`) | P
- direct flux costs `N²r_*^{2-3/p}`, diverges (L201) | — | NF (heuristic)
- cost `O(N^{-2}/log N)` per pair (L207) | `first_approach_pair` (`Stops/FirstApproach`), `exit_R_attractive` (`FirstUnion`, `FirstFinal`) | P
- `|K|²` not locally integrable (L217); stop comparison at `N^{-2/3}` (L219) | `compPaths`, `labels_bound` | NF / P
**1.5 limiting equation (L225-294)** | |
- `‖·‖_B`, Hölder bound on `ρ_h`, `K*ρ_h` (L233-237) | `Limit/{Norms,Field}`, `data_normB_le` | P
- `S_t` estimates (L238-246) | `S_estimates`, `shearOp_normB_le` (`Limit/{Shear,KernelLemma,Estimates,Translate}`) | P
- contraction, `T` small (L248-251) | `duhamel_estimate`, `nonlinear_exists` (`Limit/{Duhamel,Nonlinear}`) | P*
- existence/uniqueness in law via Girsanov (L252-254) | replaced by pathwise `onePath` + `dynkin_killed` | NF (replaced, 3B1)
- linear equation, uniqueness by TV (L254-265) | `linear_exists_unique`, `prob_solution_is_B`, `onePath_marginals_weak`, `nonlinear_unique_B`, `dual_duhamel` | P*
- `A_{j,n}` recursion (L266-281) | `translation_bound` (n=1, translations) | NF (replaced, 3B1)
- eq:lip L282 | `lip_bound` (`Limit/LipBound`) | P
- smoothness for `t>0` (L286-294) | — | NF (unused)
**Remark 3 (L295)** | — | NF (3B1)
**Section 2 (L325-)** | |
- eq:iid L345; initial discard `O(N^{-1/4})` L350 | `iid_Q_bound` (`Endgame/IidQ`), `initial_discard` (`Stops/Initial`) | P
- stopping times L355-364, `ζ`, smooth extension L365 | `zeta1`, `Good` (`Hierarchy/{Scales,Stop}`), `zetaFull` (`Stops/Lifetime`), `regProcess_eq_solOf` | P*
- eq:row L370 | `row_bound` (`Hierarchy/Scales`) | P
- eq:frame L380, "any label as 1" L387 | `frame_shift`, `nuH_exchangeable`, `nuH_frame_relabel`, `dual_relabel` | P*
**Proposition 4 (L406)**, eq:weights L410 | `prop_weights` (`Hierarchy/PropWeights`) | P*
- initial bound (L416-431) | `initial_Y_bound` (`Hierarchy/InitialBound`) | P*
- eq:flux L452 | `flux_bound` | P
- eq:marginal L462 | `dynkin_marginal` (`Infra/Dynkin/Surviving`), `hier_weak_ineq`, `hier_weak_ineq_top`, `hier_stopped_ineq` | P*
- eq:test L481, justification L493-521 | `Y_ineq`, `energy_inequality`, `energy_moll`, `weight_bracket_bound`, `muK_density` | P*
- final comparison L519-522 | `descending_comparison` (`Hierarchy/Comparison`) | P
**Section 3** | |
- eq:dual L531 | `dual_estimate` (`Hierarchy/YnormLemmas`), `dual_relabel`, `dual_free_bound` | P*
- exits (L536-581): `Q` L539, matching L558, clock L564, velocity L572 | `exit_Q`, `exit_M`, `exit_clock`, `exit_V`, `exit_total_of`, `initial_{speed,matching}` | P*
- **Lemma 5 (L596)**, eq:angular L599, lower bound L601 | `angular_holds : AngularStatement`, `angBounds_pointwise`, `angPhi_first_approach` (`Stops/Angular*`) | P* (r^{-7/8} for `∇_uΦ`)
- eq:generator L612, eq:cancel L645 | `Stops/{AngularAlgebra,PairGen}` | P
- one-sided cut-off bound L675-693, norm integral L694-708 | `angBounds_pointwise`, `AngularNorm` | P
- first approach L710-733, eq:survive L734 | `first_approach_pair`, `exit_R_attractive`, `exit_total_all`, `stop_exists_of` (`Stops/OriginalPair`) | P*
**Remark 6 (L739)** | `exit_R_repulsive` (`Stops/ExitRepulsive`), `repulsive_iid_bound` | P*
**Section 4** | |
- comparison paths `τ_i`, `Z̃_i` L753-770 | `compPaths`, `compPaths_eq_of_sol`, `comp_exchangeable`, `comp_eq_original` | P
- eq:likelihood L776 | `girsanov_klDiv` (mesh + l.s.c.) | P* (≤, not identity)
- eq:entropy L785 | `comp_entropy_path`, `comp_entropy_time`, `girsanov_klDiv_entropy` | P
- eq:labels L804 | `pair_reach_bound`, `labels_bound` (`Endgame/Close`) | P
- eq:inner L811 | `inner_bound` (`Endgame/Inner`), `shell_integral`, `inner_integrals` | P
- centred force, Schur L823-837 | `deleted_columns`, `force_decomposition'` (`Endgame/Columns`) | P
- eq:thin L862, random partition L838-861 | `thin_inequality` (`Endgame/Thin`) | P*
- claim `log E e^𝒱 ≲ D^{-1}` L868, Hanson-Wright L871-882, Heilmann-Lieb L883-905 | `thin_exp_bound`, `exp_moment_bound` (`Infra/Matching`) | P
- likelihood transfer L907, eq:close L914 | `likelihood_transfer`, `Y_second_moment`, `bias_bound` (`Endgame/{Integrand,Bias}`), `delta_good` | P*
- Gronwall `𝒜(T) ≲ N^{17/25}` L918 | `calA_bound` (`Endgame/CalA`) | P*
- `E sup|Λ_t|` L921-923 | — | NF (unused)
- blocks + Pinsker L925-928; switching cost L929-932 | `comp_block_of_calA`, `comp_block_tv_of`, `switch_cost` (`Endgame/Block`) | P*
**Remark 7 (L935)**, `β<1/3` | — ; endpoint `β=1/3` = note | NF
**Section 5** | |
- eq:transfer L954 | `transfer_le`, `transfer_small` (`Infra/Entropy`, `Endgame/Transfer`) | P
- lifetime assertion, blocks `W`, empirical L957-975 | `entropy_case_part_of`, `block_variance`, `particle_klDiv_le`, `particleLaw_symmetric`, `empirical_part_of` | P
- eq:dominate L986, Feynman-Kac L989-1015 | `forward_dominate` (`Forward/Dominate`), `weak_timedep`, `Pk_weak`, `duality`, `mollify_backward`, `Pk_small_off` | P*
- kernel contraction L1017-1025 | `forward_contraction` (`Forward/Contraction`) | P
- repulsion L1026-1035 | `forward_equality_repulsion`, `energy_exit_prob`, `repulsion_no_explosion` | P
**Note (VPFP-occupation)** | |
- path bound O L42-55 | `PathBoundPart` ← `path_bound_part` | **OPEN**
- `P(ζ≤T)` rates O L53-55 | `failureRate`; `exit_total_all` | P
- shell claim O L58-165, eq:occ-star `(*)` O L93 | `occ_shell`, `occStar_holds` (`Occupation/{Profile,ValueBound,GradientBound,GeneratorBound}`, `Endgame/Occ*`) | P*
- consequences O L166-176 (`E m ≲ N²b²`, dyadic sum) | `occ_pair_of`, `occupation_part_of`; `labels_bound_note` | P / **OPEN** (`E m`)
- `𝒜 ≲ N^{2/3}`, block, switching O L177-188 | `inner_bound_timeint`, `calA_bound_note`, `path_bound_part` | **OPEN**
- range `k=o(N^{1/3})` O L189-190 | `EntropyRangePart` ← `entropy_range_part_of` (conditional on `PathBoundStatement`) | P given path bound

## 2. Headline theorems against the frozen statements

### 2.1 Conventions common to all parts

| Point | TeX | Lean | Verdict |
---|---|---|---
TV norm | `sup_{|ψ|≤1}|∫ψ dν|` (L105) | `tvDist = (etvDist).toReal`, `etvDist μ 0 = μ univ` (Mathlib `TotalVariation/Defs:90`): `‖μ-ν‖` total mass of `|μ-ν|` (= `L¹`, twice `sup_A`) | equal. "2P(ξ≤T)" in Remark 2 and Pinsker `√(2H)` consistent. `tvDist = 0` if a measure is not finite: all measures in the claims are probabilities (`particleLaw_isProbabilityMeasure`, `firstMarginal_isProbabilityMeasure`, `Measure.pi` of probabilities, `IsForwardSol.isProbabilityMeasure` on `[0,T]`)
Entropy | `H(μ|ν)=∫log(dμ/dν)dμ`, `∞` if `μ≪̸ν` | `klDiv` in `ℝ≥0∞` (`⊤` also if `llr` not integrable); hypothesis `(⨆ N, klDiv) ≠ ⊤` | equal; for probabilities `klDiv = H`. Not the always-true `toReal` form (C5). `hasBoundedEntropy_initial` shows the hypothesis is satisfiable
Order of constants | `T,C` depend on `𝒳,c,σ,α,M_α,‖f_in‖_∞` only | `∀ I α Mα Λ, 0<α → ∃ T C, 0<T ∧ 0<C ∧ ∀ fIn ∈ IsInitialDensity …` | equal (`Λ` is an upper bound for `‖f_in‖_∞`, `Mα` an upper bound for the moment: monotone, equivalent). `I` contains geometry, `c`, `σ`, `ε`, `g`, `K` (`g` determined by the other data on the torus). Same `T,C` for the five parts. `0<α` only; `Mα<1` makes the class empty (vacuous, harmless)
Initial data class | bounded density on `Ω`, `∫e^{α|v|²}f ≤ M_α` | `IsInitialDensity`: measurable, `0 ≤ f ≤ Λ` pointwise, carried by `domain` (cell on torus), mass `1`, moment `≤ Mα` | equal (pointwise vs a.e. bound: no loss)
Torus vs whole space | `𝒳 = ℝ³` or `𝕋³` | `Geometry`; positions lifted to `ℝ³`, initial positions in `[0,1)³`, `K` periodic, paths unwrapped; `f_t`, `ν_t` carried by the cell, tests periodic | TV of lifted path laws = TV on `𝕋³` (bijection, C1); `ν_t`, `f_t` are the wrapped laws. Reading: consistent
Cemetery | `†` iff `ξ_N ≤ T`, all `N` paths | `pathMap`: `†` iff `lifetime ≤ T`; `pathMap_allCem_iff`: `P(ξ_N≤T) = particleLaw {all †}` for `N ≥ 1` | equal. `lifetime` is `⨆` over solutions on closed `[0,T]` inside `𝒪` (compact range), equal to exhaustion time (`lifetime_exit`); empty sup `=0` is excluded (`lifetime_pos` on `𝒪`, `w 0 = 0` a.s. by `wiener_ae_zero`)
`P^{⊗k}` | law on `C([0,T],Ω)` | `onePathLawCem` = `Sum.inl`-image, `Measure.pi` | equal; `P` charges no `†`
Noise | independent BM | every `W` with `IsWienerMeasure` (3 independent `IsBrownianReal`); `W` exists (`exists_isWienerMeasure`) | stronger (all realisations); particles use `Measure.pi W`, `P` the same `W`
Equation form | `dV = F dt + √(2σ) dB`, generator `σΔ_v` | pathwise integral equations with `√(2σ) • w`, `pdeOp`/`configGen` with `σΔ_v` | equal; `Δg = 4πεc` off lattice on torus = `-Δg = 4πεc(δ_0-1)` off `0`; `ε=1` repulsive, `K=-∇g`
Bochner integrals | — | `canonicalField` is `0` where not absolutely integrable: part (a) asserts integrability for all `x`, `t∈[0,T]`. `pdeOp`, `configGen`: test functions smooth with bounded support, integrands bounded. `∫ φ d onePathLaw`: `φ` bounded continuous, `P` probability | no default value is used
Suprema | `sup_N H`, `sup_t` | no real `sSup`: `⨆` in `ℝ≥0∞` (`≠ ⊤`) and `∀ᶠ N, ∀ t ∈ [0,T]` (C9) | equal
`onePath` | — | `Classical.choose` with constant default | solution exists and is unique for `w 0 = 0` (part (a) clause 4), `W`-a.s. always

### 2.2 Part by part

- **(a) `LimitEquationPart` (L111-120).** Existence of `(f,E)`; uniqueness `∀ t ∈ [0,T], f t = f' t` (never `∃!` on `ℝ`); plus joint continuity of `canonicalField` on `[0,T]×ℝ³`, absolute integrability for all `x`, boundedness, unique one-particle solution for every start point and every `w` with `w 0 = 0`. Stronger than the TeX (which asks only for existence/uniqueness). Class: `IsProbSolution` = narrowly continuous on `[0,T]` (bounded continuous periodic tests), carried by `Ω`, `f 0 = f_in`, `E` bounded Borel on `[0,T]×ℝ³`, `E_t = K*ρ_t` for a.e. `t`, `ρ_t`-a.e. `x` with absolute convergence, weak equation for `C_c^∞` (periodic in `x`, compact in `v`) tests. TeX: "narrowly continuous distributional solutions … bounded Borel representative of the drift" (L93-98): same, with the field made explicit. Uniqueness is among bounded-field solutions only, as in the TeX statement (larger class is Remark 3, NF). `limit_equation_part` holds for all `T ≤ T0`, `T0 ≤ 1`.
- **(b) `IIDBoundPart` (eq:claim).** `∀ f ∈ IsProbSolution`, `∀ W`, `N ≥ 3`, `1 ≤ k ≤ N`: `P_N(all †) ≤ C/log N` and `tvDist(P_N^{(k)}, P^{⊗k}) ≤ C(1/log N + √k N^{-4/25})`. Verbatim; `C>0` after `T` and before `fIn`. `N<N_0` covered by `tvDist ≤ 2` and larger `C` (the TeX also says "increasing `C`"). Quantifier `f` is universal, which is equivalent to the TeX given uniqueness.
- **(c) `EntropyCasePart`.** `∀ f, W`, `μ_N` symmetric (`IsSymmetric`) probability laws with `HasBoundedEntropy`: `P_N(all †) → 0` and, for every `k(N) ≤ N` with `k =o(N^{8/25})`, `tvDist → 0`. Matches L127-134. `k=0` allowed (trivial). Probability of `μ_N` is added as hypothesis (necessary: mass-2 multiples have finite `klDiv`? no: `klDiv ≠ ⊤` with mass `2` would hold for `2 f^{⊗N}` only if `llr` integrable, and then TV would fail; the TeX says "initial laws"). Initial laws need not be carried by `Ω^N`; finite entropy forces it.
- **(c') `EmpiricalPart`.** For every bounded continuous `φ` on `C([0,T],Ω)` and `ε>0`, `P_N(|⟨L_N,φ⟩ - P(φ)| > ε) → 0`, `†` tested as `0`. "Converges weakly in probability" for random measures on a Polish space is equivalent to this for all bounded continuous `φ` (tests on `C ⊔ {†}` differ by `c·(fraction of †)`, which tends to `0` since all `†` or none). Equal. The set is not shown measurable; `particleLaw` of a non-measurable set is the outer measure, still a valid statement.
- **(d) `ForwardPart`.** `∀ f`, `μ_N` as in (c), `ν_N` with `IsForwardSol` (probability on `[0,T]`, carried by `Ω^N`, `ν_0 = μ_N`, narrowly continuous, weak equation for `ψ ∈ C_c^∞(𝒪)`: smooth, support at distance `≥ δ` from the periodic collision set, compact in `v` (and `x` on `ℝ³`), periodic on the torus), `k(N)=o(N^{8/25})`, `ε>0`: `∀ᶠ N, ∀ t ∈ [0,T], tvDist(ν^{(k)}_{N,t}, f_t^{⊗k}) ≤ ε`. Uniform on `[0,T]`: yes. "Equation only on `𝒪`": yes. Weaker than the TeX only for a.e.-in-time solutions (finding 2). `f` is any `IsProbSolution`, hence the unique one.
- **Remark 2 / 6 claims.** `RepulsionNoExplosionPart`: `ε=1`, every `N`, every `z0 ∈ collisionFree` (so deterministic start, as in L1026), every `W`: `lifetime = ⊤` for `W^{⊗N}`-a.e. noise. Pathwise, stronger than "a.s. under `f_in^{⊗N}`". `RepulsiveIIDBoundClaim`: (b) with `1/log N → N^{-1/5}` in both bounds, own `T,C`. Observation: since `N^{-1/5} ≤ N^{-4/25} ≤ √k N^{-4/25}`, the TV bound is equivalent to `C'√k N^{-4/25}` (the intermediate `N^{-1/5}` is absorbed) and the first conjunct is trivial by `ξ_N = ∞`; the content of Remark 6 is "no `1/log N`".
- **Note, `PathBoundPart`.** As O L48-55: `tvDist ≤ C(failureRate + √(k/N^{1/3}))`, all `N ≥ 3`, `1 ≤ k ≤ N`, `failureRate = N^{-1/5}` for `ε=1`, `1/log N` else. For `ε=1` it is equivalent to `C'√(k/N^{1/3})` since `N^{-1/5} ≤ N^{-1/6}`.
- **Note, `OccupationPart`.** `∀ W, N ≥ 3 ∃ ζ` measurable function of (initial data, noise, independent `Exp(1)`), `ζ ≤ lifetime` pointwise, `P(ζ ≤ T) ≤ C q_N`, and `∀ i ≠ j`, `E ∫_{[0,T], t<ζ} r^{-4}1_{b ≤ r<D} dt ≤ C N^{2/3}` with `b = N^{-2/3}`, `D = N^{-3/8}`, `r` = distance modulo periods. Matches O L172-176 (`b^{-1} = N^{2/3}`). `lintegral` in `ℝ≥0∞`, no junk; `pairOccupation` evaluates `solOf` only for `t < lifetime`, guaranteed by `ζ ≤ lifetime`. Not vacuous: `ζ = 0` violates `P(ζ≤T) ≤ C q_N`, stopping at the first `r<b` gives `P ~ N^{2/3}`. Weaker than the note: finding 3.
- **Note, `EntropyRangePart`.** `EntropyCasePart` with `1/3`; equals O L189-190.
- **Frozen but not in the TeX statement:** `C12` makes the intermediate parts `∃T0>0 ∀T≤T0 ∃C`; the frozen claims ask only `∃ T C` (take `T=T0`). No weakening of a frozen statement.

## 3. Deviations and TeX issues, merged

Sources: `STATUS.md`, `DECISIONS.md` (C1-C12, P1-P5), `PLAN.md` (D1-D9, section 7), `blueprint/*.md` (deviation and gap sections, orchestrator corrections), `orders/REPORT-W{1,2}.md`, my earlier audits.

### 3A. Formalisation conventions (statement level)

1. Torus by lifted paths, cell `[0,1)³`, tests periodic (C1). `Interaction` is a structure (`g` smooth off `ℤ³`, periodic, singular part, `Δg = 4πεc`, zero mean); values of `g,K` on the periods are free (junk, never seen). Whole space: explicit.
2. Noise on canonical space `C(ℝ≥0,ℝ³)`, `W` any Wiener measure (C3); pathwise integral equations, no stochastic integral (C4, P1). `W` exists.
3. `f : ℝ → Measure Phase`, conditions on `[0,T]` only, uniqueness `f t = f' t` (C6). One-particle law with the continuous canonical field `K*ρ_t` (D6, C7); TeX (L99) says bounded Borel representative.
4. `∃ T C` instead of "computable" (D9). `T,C` before `f_in`. Parts: `∃T0 ∀T≤T0 ∃C` (C12).
5. Entropy as `klDiv ≠ ⊤` (C5); `o(N^{8/25})` by `IsLittleO`; "uniformly in `t`" as `∀ᶠ N ∀ t ∈ [0,T]` (C9).
6. Forward solutions: probabilities on `Ω^N` for `t ∈ [0,T]`, narrowly continuous, tested on `C_c^∞(𝒪)` (C9).
7. Occupation: `ζ` existential, `≤ ξ_N`, pair distance modulo periods, no `(f,E)` argument (C11).
8. Four corrections to a frozen draft before the freeze (C11): noise term inside the time integral; `1 ≤ k N` contradicted `N=0`; `w 0 = 0` in part (a); `ζ` is the stop, not `ξ_N`.

### 3B. Deviations of proof (exponents, constants, order of steps)

**B1. Limit equation (`LIMIT.md`).** No Girsanov-first construction: nonlinear Duhamel in `C([0,T],B)`, `eq:lip`, then pathwise `onePathLaw` and `dynkin_killed` (`N=k=1`), then TV uniqueness identifies marginals with `h` (order differs; statement same). Translation seminorms `‖h(·+ξ)-h‖_B ≲ |ξ|t^{-3/2}` replace `A_{j,n}` (only `n=1`); no smoothness, no Remark 3; no norm continuity in time: solutions in `L^∞(0,T;B)` jointly measurable, weak continuity by dual Duhamel (uniqueness in a larger class). Ball radius `2C_1B_0+1`. `T_0` and radius depend only on `(I, B_0(α,Mα,Λ))`; `T ≤ T_0 ≤ 1`. Torus: norms over the cell, datum replaced by periodic extension. Hypotheses added in proofs: `canonicalField_eq` needs integrability, `kconv_near_bound` needs finite `L^{256}` norm. `ρ_t ∈ L^{256}` constant uniform on `[0,T]` (G-E7, LIMIT states `(0,T]`). Gronwall in integral form.

**B2. Hierarchy (`HIERARCHY.md`).**
- Clock averaged out at once; `g_k` is the `rnDeriv` of `muK` (a priori bounded, compactly supported); `ν` finite, not probability; regularised process `Z_r`, frame change at the datum.
- `ζ_1 = 0` also on `{|B_0|>1}` (null event).
- Torus: weight `∏ω(x_i)` (TeX: `ω=1`, correct on `𝕋³` but not on the lift); transport costs `Σ|v_i|` not `|v_1|`.
- `r_*=(NL²)^{-1}` for `ε=1` throughout (TeX: only in Remark 6).
- Energy constant `p(p-1)/(2σ)+p/2` (not the sharp `/(4σ)`); `Y_k'` used only in integrated form; `energy_static` needs `p ≥ 3`.
- `prop_weights` stronger: no `A_0<A`, `C_0` independent of `A,M,T`, `T ≤ log 2/κ`; `λ_0 ≈ min(α/8,1/(2c))`, `κ = (4σ+512)λ_0+1`, `C_* = 2cκλ_0/256+1`.
- `initial_Y_bound` by interpolation `p-1=255` (shorter than TeX).
- `Ynorm` lemmas need `SFinite` (else `rnDeriv` junk).
- `K_neg` (oddness) proved on the torus (needed by Schur columns).

**B3. Stops (`STOPS.md`).**
- Masses weighted by `e^{-A_{ζ_1}}` instead of probabilities of `ζ`; the step `e^{-A_{ζ_1}} ≤ e^{-A_{mδ}}` (not in TeX).
- `dual_relabel` explicit (`h` invariant under common shifts of positions and velocities, correction 4); velocity mesh `M√L-4` (TeX `-3`).
- Itô replaced by `dynkin_killed`; `Φ` modified inside `r<r_*/2` and cut at `|u| ~ 2M√L+1` (not `C³_b` as `|u| → ∞`); restriction of the first-approach bound to `¬Disc` (TeX writes `{ζ>0}`).
- Order of choices `A_0 → M → A ≥ max(A_1,A_{0,m}) → T` explicit (G5); `T := min(T, log 2/κ)`; `T_0` before `C` in `first_approach_pair` (`C` depends on `T_0`).
- `lem:angular`: the bound for `∇_uΦ` proved with `r^{-7/8}` instead of the TeX's `r^{-1/2}`; sufficient (exponents `76/85` and `754/255<3`); `AngularStatement` (`d = r_*√L`) is not enough for the note (`d=K_0 h`, G-E6, 400-600 lines new, done in `Occupation/`).
- `stop_exists` extra interface: stopping time, relabelling invariance, adapted, `ζ=0 ∨ ζ=⊤ ∨ ζ<lifetime` (G-E1), `FluxBound` (G-E2), `DynkinPair` for all horizons `T'≤T` (G-E3); `stop_in_original_variables` drops `c.Ok`, `T ≤ 1`, flux, dynkin (these are restored through `OriginalParams` in `stop_exists_of`).
- `ζ` measurable everywhere, `0` on `{w(0)≠0}`; `ExitRAttractiveStatement` was an implication for `ε=-1`; `energy_exit_prob` requires `z0 ∈ 𝒪` (false otherwise: `g` junk at collisions); `potential_on_Aset` requires `2 ≤ N`; `exit_R_repulsive` uses the favourable sign of the potential (G4).
- Constants order in `exit_total`: `A_{0,m}; l0,C0; A_1,M_1; M; CA,T0,Cs0; C,N_0` (first version circular).

**B4. Girsanov, Dynkin (`GIRSANOV.md`, `DYNKIN.md`).** Discrete change of measure on a mesh (`e^{-Λ}`, Gaussian shift), then mesh limit by lower semicontinuity of `klDiv`: `H ≤ ½E∫Σ|δ|²` only (no identity `EΛ = 𝒜/(4σ)`, no `E sup|Λ|`); general initial law (`girsanov_klDiv_entropy`). Dynkin formula for `C³_b` test functions by a mesh argument; `E ψ(Z_{t∧ζ})` for the frozen process.

**B5. Endgame (`ENDGAME.md` §11-§16).**
1. `tvDist` is `L¹` (factor 2 relative to `sup_A`), Pinsker `√(2KL)`; `Block.lean` uses `tvDist ≤ √(kB/(σN))` for any `B ≥ calA`.
2. `+1` terms of eq:close absorbed in `D^{-1}`; Gronwall integral form; `E(m+1)²/N ≤ 2E(m+1)`.
3. Likelihood transfer through `gibbs_le` with `V` bounded (`≤ qN C_A²`) instead of `E e^{V-Λ}`; `Y_second_moment`, `likelihood_transfer` take `DeltaGood`, `CompEqOriginal`, `CompEntropyTime` hypotheses on `S`.
4. `delta_good`: per-`N` bound `Cδ ∝ b^{-2}` (not `N`-uniform); enough for Girsanov.
5. `T := min(T_stop,T_1)`, common `T_0`; constants' order explicit; `A_0^E` separate from STOPS' `A_0`.
6. `thin_inequality`: row hypothesis on `Q` (counterexample to the old form: all `x_i` at one point); sharp `1_{|x|≥D}`, `1_𝒢` kept (P4); `force_decomposition` needs `0<D`, `0≤b` (counterexample with free lattice values of `K`), column bound from `K_neg`.
7. `weak_timedep` (G-E4, "testing gives" in the TeX): first form false (supports approaching collisions); now uniform `δ,R`, proof on a time mesh.
8. `switch_cost`: `tv ≤ 2(P(ζ≤T) + kE m(T)/N)`, `C=N_0=0`; `comp_block_tv_of` with `e=17/25`; `mAct` expectation `= N·P(τ_i≤T<ζ)` by relabelling.
9. `OccupationPart` for all `W,N` (no `(f,E)`); `OccShell`/`OccPair` quantify `T,c`; dyadic shells; `N<N_0`: `ζ=0`.
10. For `ε=1` the weight in `starIntE` has the favourable sign `e^{-λa/r}`; `OccStar` stated for both signs.

**B6. Forward (`FORWARD.md`).** `u_j` is only Lipschitz (no differentiation of the flow): weak backward equation by duality, mollification in `z`, limits `ε→0, δ→0, n→∞` explicit; `D_1,U,V` explicit sets (`V` open); `duality` needs periodic killing `η` on the torus (counterexample, W1); `forward_equality_repulsion` for `ε=1`; `forward_part_of` assumes `0<α` (via `solution_data`) and an existing Wiener measure; `forward_contraction` assumes `IsProbabilityMeasure (initialMeasure fIn)` (from `IsInitialDensity`).

### 3C. TeX errors and gaps (for the authors)

No false statement found. Re-derived without error: `d_0=765/256`; matching exit `3+3/p-(13/20)(2d_0-1) = -571/2560`; clock `-1477/5120`; `at zero -453/512`; discard `N²D⁶=N^{-1/4}`; `N²d²=1/L`; balance `N²b^{d_0-1}=b^{d_0-4}=N^{2/3+2/p}=N^{259/384}<N^{17/25}`; `N^{1+1/p}D^{2(d_0-2)}=N^{269/1024}`; `76/85`, `244/255`, `781/816`; `eq:generator` and `eq:cancel`; `E Λ = 𝒜/(4σ)`; `eq:transfer`; `Y = 16E_*[M1|C]` and `q/256`; Hanson-Wright step (`q ≤ 1/(4C_A²)`, `-log(1-x) ≤ 2x`); `(log Z)'` formula and `J=C/(ND²)`; the integrated comparison `y' = C_Ay(1+y)`; the dyadic sum (O L173-176); Remark 3 chain (`m_R`, `13/3`, `m_R(1+m_R)`); Remark 7 (`-1/3+2/p<-β`); numbering of references in the note (Lemma 5, Remark 6, (3.5)). Imprecisions and gaps:

- **T1** (L135-137, L976-1035): "probability solution of the forward equation" is not defined (measures on `Ω^N` or on `𝒪`? narrowly continuous or a.e. in time? how is `ν_t^{(k)}` defined if `ν_t` charges `𝒪^c`?). The proof only produces a subprobability on `𝒪` at each time. Resolved in Lean by C9.
- **T2** (L93-98): `E_t f_t` for a measure `f_t` needs `E_t` defined `f_t`-a.e.; the representative must equal `K*ρ_t` `f_t`-a.e. for a.e. `t`.
- **T3** (L99-101 vs L764-768): `P` is defined for a bounded Borel field (uniqueness in law via Girsanov, L252), but the comparison needs pathwise uniqueness, hence the continuous representative `K*ρ_t` and `eq:lip`. State it.
- **T4** (L596-605): `ŵ` is written with `-a/r` (attraction); for repulsion the exponent is `+a/r` (still `ŵ ≲ w_2`, `‖·‖_*` monotone). On the torus `ŵ` must carry `ω(x_1)ω(x_2)` if positions are lifted.
- **T5** (L552): "take `i` as origin in `eq:dual`" needs the relabelling lemma (symmetry of the stop rule and of the frame centred at `i`).
- **T6** (L493-521): the integrated justification (restriction to a large ball, monotone convergence for `Y_k`, "apply `eq:flux` again for the signed fluxes") omits the passage to the unrestricted system and the measure-theoretic details (existence of `g_k` as density, `Y_k<∞` a priori).
- **T7** (L313-323): `‖j‖_1 ≲ 1+m_R` is used but not stated (true: `j ≤ ∫(1+|v|^{10})q`).
- **T8** (L539-557): the order of constants `A_0 → M → A → T` ("we choose `A,M`") and the dependence of `C` in `first_approach_pair` on `T_0` are implicit.
- **T9** (L690-693): the bound `|∇_uΦ| ≲ (1+|s|) r^{-1/2}G` was not reproduced (Lean has `r^{-7/8}`); the TeX estimates `∂_ℓ`-part `≲ r^{-1/2}`, `∂_s` and `η'` parts `≲ r^{-1/8}`, so it looks correct, but is stated without proof. It enters the note at O L135-137 (`r^{-1/2-2δ}`).
- **T10** (L720-727): Itô applied "on `{ζ>0}`": needs `Φ` cut for large `|u|` and modified below `r_*/2` to have bounded derivatives (no gap in the argument, since velocities and distances are bounded before `ζ`); and the restriction to `¬Disc` is essential since the discard mass `N^{-1/4} ≫ d²`.
- **T11** (L1017-1025, L135): the sentence "Theorem 1 recovers [FW, Thm 1.3]" (L172-176) depends on Remark 3 and the notion of solution in [FW]; Remark 3 is only sketched.
- **T12** (L411, L482): `‖J_{i,k}‖_{L^p(w_k)} ≲_A C_0^{(k+1)/p}` and "`|v_1|` absorbed by `κ`" are for `ℝ³`; on the lifted torus the weight in all positions is needed (3B2).
- **T13** (L921-923): `E sup|Λ_t| ≲ N^{17/25}` follows from `E sup|M| ≲ (E⟨M⟩)^{1/2}` and `EΛ`, but is not used later and not formalised.
- **T14** (L739-748): in Remark 6 the replacement `1/log N → N^{-1/5}` is absorbed by `√k N^{-4/25}` in the TV bound; the first bound is trivial by `ξ_N=∞`. The content is the removal of `1/log N` in the TV estimate. Same in the note (`N^{-1/5} ≤ N^{-1/6}`).
- **T15** (L957-975): the block-variance step needs `2k ≤ N`; the bound for larger `k` is the trivial `2`.
- **T16** (L145-150, Remark 2): "assign arbitrary paths on failure" changes TV by `≤ 2P(ξ_N ≤ T)`; not proved, trivial.
- **T17** (L117, abstract): "computable from the proof": not a mathematical claim.
- **T18** (O L40-44): "Take `N` large enough that `4D ≤ r_0/2`" and "N≥3" in the Lean claims: small `N` by `C`.

## 4. Open work, in order

1. `path_bound_part` (W2): `labels_bound_note` (`E m ≲ N²b²` from `occ_pair_of`), `inner_bound_timeint`, `calA_bound_note` (`𝒜 ≲ N^{2/3}`), then `comp_block_tv_of` with `e=2/3`-version and `switch_cost` (`C=0`). Then `OccupationClaim` and the full conjunction follow from `all_frozen_of`.
2. Optional statement cleanups (none required): findings 2-4 of section 0.
