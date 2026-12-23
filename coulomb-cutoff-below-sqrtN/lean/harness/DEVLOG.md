# Deviation log (terse; rendered into DEVIATIONS.md by repo-scribe)

Format: paper label | what the paper does | what the Lean does | effect | declarations
Planned at Phase 1 (details in PLAN.md §7.2; identifiers there are provisional, DEVIATIONS.md assigns final ones):
- S4/D1 | theo:main (rev4), theo:main (rev3) | f solves VP for t ≥ 0; [−1,0] by time reversal in the proof | IsClassicalVPSolution on all t ∈ ℝ | narrower (equivalent given existence on ℝ, I5) | IsClassicalVPSolution
- S8/D2 | eq:tv | ‖·‖_TV total variation mass | Mathlib tvDist | different form (factor absorbed in C) | marginalLaw, tvDist
- S7/D3 | theo:main | "with probability ≥ 1 − C_D N^{−D}" | outer measure of the bad set ≤ C_D N^{−D} | different form
- D4 | theo:main | class of f unstated | any IsClassicalVPSolution with f 0 = f_in; eq:bounds derived | choice
- D5 | theo:main | eq:log and eq:tv "with probability" | eq:log probabilistic, eq:tv deterministic | choice (reading)
- D6 | theo:main | N large | ∀ N ≥ 2 | different form
- D7 | prop:fixed | o(p), N large depending on A | explicit quantifiers ∀A ∀δ ∃N₀ | different form
- D8 | lem:omit | 0 ≤ H ≤ 1, used once, 𝒢 implicit | H ≤ 2, finite family, explicit 𝒢 | stronger/choice
- D10 | eq:transfer | λ ≤ Bp | every B > 0 | different form
- D11 | eq:force (3.3b) | any prescribed I | each fixed I | different form
- D12 | rev4 §1.1 dichotomy | sketch | theorem for independent characteristics | choice
- D13 | rev4 Remark 6(d), Remark 7 (H^{−r}) | cited from rev3 | delivered in Stage B | choice
- D15 | rev3 Thm 1(b) | +∞ convention | positivity clause | different form
- D16 | rev3 N^{o(1)} | N^{o(1)} | ∀σ>0, ≤ C_σ N^σ | different form
- D17 | rev3 extended range | if eq:disp | DispersionHyp as hypothesis | as stated
- D19 | S3 | the particle flow | all flows Φ with Φ 0 = id and the ODE | different form
Phase 2 review (2026-12-16):
- prop:fixed (Prop 3) | locally Lipschitz P with |𝓡 − 𝔇_N P| ≤ CAp off mass e^{−Ap}; derivatives a.e. | `FixedTimeEstimate`: explicit Q with P(t,Z(t)) − P(s,Z(s)) = ∫_s^t Q along a.e. trajectory, |𝓡 − Q| ≤ CAp off a measurable G of slice mass e^{−Ap}; P, Q may depend on A, δ; N₀ uniform in the data class | different form (P depending on A, δ: weaker, sufficient for theo:main) | FixedTimeEstimate, FixedTimeBad
- theo:main / class of f | "let f solve (eq:vp)" | IsClassicalVPSolution: f ∈ C¹, E continuous, C¹ in x with continuous ∇ₓE, bounded on bounded time intervals | choice (usual notion of classical solution) | IsClassicalVPSolution
- eq:data | ∇ log f_in, ∇² log f_in ∈ L∞ (Euclidean norms on ℝ⁶) | norms of fderiv/iteratedFDeriv on Phase = Pos × Pos (max of the Euclidean norms of the factors) | different form (B changes by a bounded factor; B universally quantified) | IsShortDatum
- Remark 7 | one time t for the finitely many pairings | a time t_k per pairing | stronger | FluctuationStatement
- Remark 6(b) | P(A_{r_N}) → 0 for the tagged particle | sup over all labels → 0 | stronger (equal by exchangeability) | EncounterStatement
- eq:tv | ‖·‖_TV (undefined in the paper) | Mathlib tvDist = |μ−ν|(univ) | none (L¹ reading) | tvDist
- eq:glz (3.1) | cites Giné–Latała–Zinn 2000 Thm 3.3 | proved in the library by a different route (Rosenthal in sum form with C = 3 by a leave-one-out argument, Gram kernel, interpolation, absorption; no Talagrand inequality) | different route | glz_decoupled_moment, Infra/Probability/{MomentInequalities,GLZSteps,GLZGram}.lean
- lem:omit step (4) | levels u ≤ 1 | levels up to u = 2 (H ≤ 2, D8): group sizes k ≥ √D₀/2, constant c = 1/1200 | different form | omit_failure_prob_le
Phase 3 (session 2):
- R4.2 step 2 (stopping, A.S2.9) | change of measure, measurability implicit | `stopped_failure_prob_le` gains hypotheses `∀ u, Measurable (Φ u)`, `Measurable (f t)` (Φ (-t) is needed for the measurability of F_N(t)) (statement change after freeze by the orchestrator, after a prover's STATEMENT_ISSUE with a counterexample: a non-measurable Φ t makes the push-forward 0); discharged at use (flow and classical solution continuous) | different form (no loss for theo:main) | stopped_failure_prob_le
- R4.2 step 5 (mesh, A.S2.12) | measurability implicit | `sup_P_small_on_mesh` gains `∀ u ∈ Icc s T, Measurable (f u)` (same change of measure as A.S2.9); discharged at use | different form | sup_P_small_on_mesh
- R4.2.7 (eq:transfer, A.S2.7) | measurability implicit | `transfer_bound` gains `Measurable (Φ t)`, `Measurable (Φ (-t))`, `Measurable (f t)` (statement change after freeze by the orchestrator, after a prover's STATEMENT_ISSUE: non-measurable `f t` makes `μ_t` a lower integral, counterexample with N = 1, S = univ); discharged at use from continuity, as for A.S2.9 | different form | transfer_bound

## 2026-12-16 — `norm_selfField_le_split` (A.I5.1 decomposition lemma) re-parenthesised
`∫ ζ in S₁, a + ∫ ζ in S₂, b + …` parsed as one integral containing the rest; each integral is now
parenthesised. Decomposition lemma (not a paper statement); meaning as intended in the notes;
only use `pfaffelmoser_increment`. Done by the prover, accepted by the orchestrator.

## 2026-12-16 — `VPBounds.exp_moment` (eq:bounds) and `velocity_exp_moment` (A.I4.4)
STATEMENT_ISSUE from the §4 prover (A.S4.14, `DN_weight_le`, first clause `max_i |v_i| ≤ C_A p`):
`VPBounds` (pointwise decay `f_t ≤ C e^{-c'|v|}`, unit mass, log bounds) does not bound
`μ_t(|v| > R)`, since the decay is not integrable in `x`. The paper gets the clause "by the
exponential moment" (rev4 L637), which it propagates in the discussion of `eq:bounds` (L284).
Change: new field `VPBounds.exp_moment : ∫⁻ ofReal (e^{c'|v|} f_t) ≤ ofReal C`; new infrastructure
theorem `velocity_exp_moment` (Infra/VP/Bounds.lean, sorry) and the same clause added to
`vp_bounds`. No existing proof constructs `VPBounds`; consumers are unaffected. True for
the solution with `c' = c` (moment of `f_in`, velocity drift `≤ (T+1) sup ‖E‖`). Oleans of the 35
downstream modules regenerated (`harness/scripts/regen.py`, new).

## 2026-12-16 — `flow_fderiv_holder` (A.I4 decomposition piece, FlowTools) gains `[Nontrivial E]`
STATEMENT_ISSUE from the FlowTools prover: on the zero space (`F = 0`, `φ = id`, `Λ = -1`,
`α = 0`, `β = Cφ = 1`) every hypothesis holds and the right-hand side is negative; checked in Lean.
Change: instance argument `[Nontrivial E]` (then `hH` forces `0 ≤ Λ`). The only consumer,
`characteristic_fderiv_holder` (Stages), works on `Phase`, which is nontrivial; it compiles
unchanged. Not a frozen paper statement (decomposition piece of A.I4); no paper claim changes.

## 2026-12-16 — `two_partner_second_moment` (A.S4.19) gains the hypothesis `0 ≤ B`
STATEMENT_ISSUE from the TwoPartners prover: with `I ∩ 𝒢 = ∅` (e.g. `I = ∅`), `B = -1`, `S = 1`
the hypotheses hold, `X = 0`, and the second conjunct reads `0 ≤ -1`. Change: new hypothesis
`0 ≤ B` (after `S B`). In the paper `B` is the row bound `D₀ τ³ M/ε > 0`, so no paper claim
changes. The proof is now `two_partner_second_moment_of_nonneg` (TwoPartnersAux). No consumer
yet (Colouring does not use it); Colouring compiles unchanged.

## 2026-12-17 — `averaging_core` (A.S4.23): `N₀` of clause 3 chosen before the context; split
The frozen form `∃ C₂₃ κ N₁, ∀ c, Fits → (1) ∧ (2) ∧ ∀ A δ, ∃ N₀, …` lets `N₀` depend on the
context `c` (hence on `fin, f, ψ`), but `FixedTimeEstimate` (A.S2.8) needs `N₀` before
`fin, f, ψ` (REVIEW_FINDINGS F1, F31): `fixed_time_of_averaging` was not derivable from it. New
form: `∃ C₂₃ κ N₁, (∀ c, Fits → (1) ∧ (2)) ∧ ∀ A δ, ∃ N₀, ∀ c, Fits → ∀ N ≥ N₀, (3)`, which is
stronger, as the paper's uniformity requires. The three clauses are new sorried nodes
`Qfixed_poly_bound` (A.S4.23a, AssemblyPoly.lean), `Pfixed_flow_identity` (A.S4.23b,
AssemblyFlow.lean), `fixed_bad_set` (A.S4.23c, AssemblyBad.lean); `Dpair`, `DNop`, `Qfixed`
moved verbatim to AssemblyDefs.lean. `averaging_core` and `fixed_time_of_averaging` are now
proved from them (with `vp_bounds_holds`, `exists_cutoffProfile`, `exists_vlasovCharacteristic`).

## 2026-12-17 — `two_partner_tail` (A.S4.20) loses the hypothesis `|𝒢ᶜ| ≤ K₁ p`
Reported by the Colouring prover: the hypothesis was never used by the proof, and the consumer
`colouring_good` cannot supply it (eq:good gives `|𝒢ᶜ| ≤ C₀ (log N)^{κ₀} p`, not `≤ K₁ p` for a
constant `K₁` when `κ₀ > 0`). Change: `K₁` and the hypothesis removed (a stronger statement). The
prover's verbatim copy `two_partner_tail_prescribed` was deleted; Colouring uses the theorem.

## 2026-12-17 — `q_r_asymp` (A.S1.5) and `closeEncounterDichotomy` (A.S1.4) gain `hω : ω = 1 ∨ ω = -1`
The statements quantified over an arbitrary real `ω`; the paper fixes `ω ∈ {±1}` throughout, and
every a priori bound the proof needs (`vp_bounds`, the transport identity
`map_characteristic_eq_of_lipschitzOn`) carries this hypothesis. Change: the hypothesis is added to
both (no other consumers). This matches the paper's standing assumption.

## 2026-12-17 — `AvgCtx.Qfixed` (A.S4.23): `𝔇_N(w_i w_j)` written by the product rule
Reported by the fixed_bad_set prover: the clause-3 proof needs `𝔇_N(w_i w_j) = d_i w_j + w_i d_j`
at every configuration, which for the Fréchet `DNop` of the product requires joint
differentiability of the weights in `(t, Z)` everywhere (C¹ dependence of the characteristics on
the base time, not in the library). Change: the third term of `Qfixed` is now
`(DNop w_i · w_j + w_i · DNop w_j)(P^τ - P^m)`, the paper's `𝔇_N(w_i w_j)` expanded by the product
rule (the paper treats the weights as smooth). Where a weight is not differentiable its `DNop` is
`0`, which satisfies both properties clause 3 uses (vanishing on good labels, the derivative bound);
clause 2 holds a.e. by Rademacher for each weight; clause 1 bounds each `DNop w_k` by the Lipschitz
constant. `averaging_core` and Proposition 3 (`Q` is existential there) are unchanged.

## 2026-12-17 — Stage B (rev3) statement layer: readings and clauses fixed at the Phase 2 review
- D20 | theo:main (rev3), "C depending on … the data in eq:data" (L200-202, Remark 2(iii) L240-242) | constants depend on the datum's bounds and on bounds of the classical solution on [−1,T+1] | ∀ datum (W, n, f_in) ∃ C (IsLongDatum hides its constants) | choice (reading); uniformity over data with given constants is not claimed | LongMainStatement (Long/Statement.lean), VisitsStatement, FluctRateStatement, LogCorrectionStatement, PathsStatement
- D21 | prop:log (rev3 Prop 5, L668-681) | "locally Lipschitz P with 𝔇_N P" | ∃ P, Q with P(t,Φ_t Z₀) − P(s,Φ_s Z₀) = ∫_s^t Q along a.e. flow line (the only use, §2.3 L713-720) | different form (rev3 analogue of D7) | LogCorrectionStatement (PropLog.lean)
- D22 | theo:fluct (rev3 Thm 4, L312-326) | 𝒵_N ∈ C([0,T], H^{-r}), E sup, convergence in law | added `FluctRegularityStatement` (L² Fourier transforms, continuous and Borel paths, AEMeasurable sup), so fluctElement/fluctPath/lintegral are never junk | stronger (makes explicit what the paper asserts) | FluctStatement, FluctRegularityStatement (S1Intro/Fluct.lean), fluct_regularity
- D23 | eq:g, eq:score (rev3 B.2.8, L530-548) | g_t = g_0 ∘ flow, ψ = ∇_v log g; regularity used implicitly | added: (t,z) ↦ g_t(z) jointly C¹ on ℝ × ℝ⁶; (t,z) ↦ ψ_t(z) differentiable on (−1,T+1) × ℝ⁶ (flow C¹; second derivatives of the flow L530-533) | stronger (needed by taylor_identity; the paper's "derivatives a.e." L1509 does not give differentiability along paths) | referenceDensity_bounds (ReferenceDensity.lean)
- D24 | eq:disp (L193-199) | for 0 ≤ s < t ≤ T | as printed (used only in §5.6 at times in [0, t_*]) | none | DispersionHyp

## 2026-12-17 — `pair_derivative` (B.4.12): `hU` weakened to continuity near `[t, t + l]`
Reported by the fixed_time_core prover (STATEMENT_ISSUE): the hypothesis `hU` asked for continuity
of `u ↦ U^{K^τ}_u(φ_{u,t} z̃_i, φ_{u,t} z̃_j)` on all of `ℝ`, but the density bounds
(`referenceDensity_bounds`) hold only on `[-1, T+1]`, so the consumer (`rcal_sub_flowDerivCap_eq`
in FixedCoreDet) cannot supply it. The Leibniz rule for `P^l = N⁻¹ ∫_t^{t+l} (1 - (u-t)/l) U_u du`
needs only continuity at the lower limit and local integrability. Change:
`hU : ∃ δ > 0, ContinuousOn F (Set.Ioo (t - δ) (t + l + δ))` (a weaker hypothesis, so a stronger
statement; the proof is still sorried and no other consumer exists).

## 2026-12-17 — `MidSpeedCountStatement` (B.5.6): dyadic range widened to `C_c L^{-eSlow}`
Reported by the ProofPaths prover (STATEMENT_ISSUE): `paths_of_pathcount` needs the partners
contacted at a speed `w` just below `L^{-eSlow}`, the lowest speed counted by
`PathCountStatement`. The initial phase distance of such a pair can be up to `L_T w`, where
`L_T ≥ 1` is the data-dependent Lipschitz constant of the characteristics. So pairs with initial
distance in `(2 L^{-eSlow}, L_T L^{-eSlow}]` were counted by neither black box. The paper says
"initial phase distance `O(W)`", which covers them. Change: the dyadic cap
`L^δ η 2^k ≤ L^{-eSlow}` became `≤ C_c L^{-eSlow}` (`C_c ≥ 1` is already quantified in the
statement). `mid_speed_count` is still sorried and its route is unchanged. The extra bins cost
`C_c³ η L^{-0.015}` in the sum. The prover's copy, `MidSpeedCountWideStatement`, has been deleted,
and `paths_far_impulse` now takes `hm` only.

## 2026-12-17 — Build options: `autoImplicit = false` in single-file checks
`lake env lean` does not apply the lakefile's `leanOptions`, so the single-file checks allowed
auto-bound implicits that `lake build` rejects (found in `Short/S3Product/ForceInner.lean`: two
lemmas used `ω` unbound; fixed by adding `{ω : ℝ}`, which leaves the signature unchanged).
`harness/scripts/regen.py` now passes `-DautoImplicit=false -DrelaxedAutoImplicit=false`, and
a full scan of all 303 modules with these options found one more case (`Long/S3Shift/TwoAux.lean`: `T L` unbound in two lemmas; fixed with `{T L : ℝ}`).

## 2026-12-17 — Occupation ball factor: `0 < C₁` added along the Proposition 5 chain
Reported by the rowsB prover (STATEMENT_ISSUE). `OccupationCondition β C₁ C₂` (rev3 `eq:occ`)
counts the particles in the balls `B_{C₁η}(x) × B_r(v)`. For `C₁ ≤ 0` these balls are empty, so
the condition holds for every configuration (when `C₂ ≥ 0`). Each "with parameter `A` on `eq:occ`"
claim then becomes an unconditional bound outside measure `e^{-Ap}` for every `A`. For the row
bounds this is false: clusters of `≳ L^σ` close neighbours have probability `≫ e^{-Ap}`. In the
paper `C₁` is a positive ball factor. Change: the hypothesis `0 < C₁ →` now follows
`∀ C₁ C₂ : ℝ,` in
- the frozen `rowsB_bound` (now `:= rowsB_bound_of_pos`), `quadrows_bound` and `H_row_bound`
  (ExpLinear);
- the §4 shells `PairFixedTime` and `PairFixedTimeShift` (S4Pair/Defs; every instance is
  still sorried);
- the Phase 3 statements `fixedCore_origGood`, `fixedCore_newGood`, `fixedCore_main`,
  `FixedTimeCoreStatement` and `LogCorrectionEventually`;
- the frozen top-level `LogCorrectionStatement` (Proposition 5, fixed-time clause).

The only consumer, `long_deduction` (DeductionAux4), uses ball factor `1 + |C_P| > 0`. The
deterministic §3 statements (`det_expansion`, `shiftImage_of_good`, `exp_linear_term_le`,
`transfer_through_change`) carry `C₁` only through `ShiftGood`/`ShiftImage` and are unchanged.
§6 already had `0 < C₁`. All changes are weaker statements; the proofs of the consumers are being
repaired.

## 2026-12-17 — `trajectory_constant_lower_bound` (B.6.7): `4 ≤ C₀` added
Reported by the §6.1 prover (STATEMENT_ISSUE). The statement asks for a lower bound on any constant
`C` for which `ℙ(ℰ_N > Cη) ≤ C' N^{-D}` holds for all kernels of the class
`IsCutoffKernel ω ε C₀`. For `C₀` below the universal constant of `eq:core` (for example
`C₀ < 0`) the class is empty, so the hypothesis is vacuous and the conclusion false (take `C = 0`).
Change: `4 ≤ C₀ →` after `∀ C₀ : ℝ,`. With it the class contains `maxCutoffKernel`
(`maxCutoffKernel_isCutoffKernel`, constant 4; `IsCutoffKernel` is monotone in `C₀`). This is a
weaker statement; the proof is sorried and the statement has no consumer.

## 2026-12-17 — `eq:det` (B.3.8): pairwise differentiability; enlarged rows in `ShiftGood` and `eq:quadrows`
Reported by the §3 prover. Confirmed by the lean-expert in CRUX mode.
(1) `det_expansion` asserted `0 < det (fderiv S Z̃)` at every image point. `IsCutoffKernel` gives
`K_ε` only Lipschitz, so `S = shiftInverse` and the pair maps `d_{ik}` need not be differentiable.
Where they are not, `fderiv = 0` and the claim fails. Differentiability of `S` alone is not
enough, since `div_v d_{ik}` in `hShift` uses each pair map. Change: the hypothesis
`∀ i k, i ≠ k → DifferentiableAt ℝ (fun p => d(p.1, p.2)) (Z̃ i, Z̃ k)` is added. The consumer
`transfer_through_change` applies the area formula off a null set (Rademacher plus null images
under locally Lipschitz maps). The paper treats `d` as smooth.
(2) The expansion needs the rows at the new points `Z̃`, namely `∑_i J_i(Z̃)² ≪ p` and
`∑_i B_i(Z̃)² ≲ 1`. Since `|ṽ - v| ≤ η` moves the relative path by `≤ 4mη ≪ ε`, these are
controlled by the enlarged rows at `Z = S(Z̃)` (rev3 L1033-1034, "with enlarged original rows").
`ShiftGood` had only the original quadratic rows. Change: new definitions `AvgCtx.bRowEnl` and
`AvgCtx.jRowEnl` (row sums of the existing `bPairEnl` and `jPairEnl`, support `|R| ≤ 8m`). The
last two conjuncts of `ShiftGood` and the conclusion of `quadrows_bound` use them. Paper support:
L959, "the same estimates with any fixed enlargement of the support". The new statements are
stronger than before (`bPair ≤ bPairEnl`, `jPair ≤ jPairEnl`), so `quadrows_bound` (sorried)
claims more. The consumers (`ShiftGood.half`, `shiftImage_of_good`, `fixedCore_origGood`) compile
unchanged. `det_expansion` is still sorried.

### 2026-12-17 — §5 slow partners: leaf re-split (orchestrator, non-frozen)

The agent leaf `slow_partners_fixed` (μ_a^{⊗N}-probability ≤ C N^{-D} e^{-Bp} at every start)
was too strong at global starts (a = 0, ℳ ≈ L^{4.54} < p): the printed proof (rev3 L1748-1750)
uses there the independence of the initial marks, with no transfer cost. Replaced by
`slow_partners_local` (local scales, `IsLocalPathScale`, bound C N^{-D} e^{-Bp}, absorbed since
ℳ ≥ 𝒫) and `slow_partners_global` (global scales, `IsGlobalPathScale`, under `initialLaw` directly,
bound C N^{-D}). `IsPathScale ↔ IsGlobalPathScale ∨ IsLocalPathScale` holds by `Iff.rfl`. The frozen
`SlowPartnersStatement` is unchanged and `slow_partners_excluded` is proved from the two leaves.

### 2026-12-17 — §4 `rowg_measurable_HDg` restated (orchestrator, non-frozen leaf)

STATEMENT_ISSUE from a prover: the leaf `rowg_measurable_HDg` (RAux.lean, created in the §4
decomposition 0e1e213) quantified over an arbitrary `PairEnv e` with hypotheses on `e.f`, `e.φ`
only; `HDg` depends on `e.g` (`mu`, `score`, `Ukernel`), which was unconstrained. Restated for the
environment of the datum: `PairDatum … → PairSol … → Measurable (fun q => (⟨…, referenceDensity …,
…⟩ : PairEnv).HDg N q.1 (q.2 i) (q.2 k))`. Both callers (`rowGood_measurableSet` in R.lean,
`rowGood_exists_long` in ActiveAux.lean) have `hD`, `hS` and the literal environment; frozen
statements unchanged. Remaining obstacle for this leaf and for `gP_tau_measurable_det`,
`bad_pair_rel_measurable`: the measurability lemmas of MeasAux.lean sit downstream (MeasAux imports
FixedCoreDet); planned: move the generic ones to an upstream module.

### 2026-12-18 — §5 `same_third_particle_bound` (B.5.10) moved ThirdParticle.lean → ProofPaths.lean (orchestrator)

The frozen theorem keeps its name and statement (`ThirdParticleConclusionStatement`); only its file
changes. Its proof `third_particle_of_estimates multiplicity_bound multiplicity_ext_bound
(second_transfer second_estimate) third_particle_det` uses `MultiplicityExtStatement`, which is
defined in ProofPaths.lean (downstream of ThirdParticle.lean). The prover had added a copy
`third_particle_bound` there and left the frozen stub sorried; the stub is deleted and the copy
renamed to the frozen name. Sole consumer `paths_of_section5` updated. Open for review: the leaf
`ThirdParticleDetStatement` is to be checked against the extended range of the prover's
decomposition.

### 2026-12-18 — §7 `hNegPairing_linFluctElement` (B.1.13) moved FluctDefs.lean → S7Fluct/PairingIdentity.lean (orchestrator)

Frozen name and statement unchanged (checked verbatim). Its proof needs the H^{-r} pairing
representation and the Fourier side of `linFluctElement` (ConvergenceAux, Adjoint), all downstream
of `Long/S1Intro/FluctDefs.lean`; the only consumer is `S7Fluct/OneParticle.lean`, which now imports
the new file. Proved there from two leaves (`linFluctFourier_memLp`, M-H;
`linFluctPairing_eq_fourier_integral`, H). Note: the statement holds for `r > 3` only because
`adjoint_bounds` gives a sup bound on `b_0^{t,cos⟨ξ,·⟩}` independent of `ξ`.

### 2026-12-18 — §5 second estimate and third-particle chain restated (orchestrator, B.5.10/B.5.11)

STATEMENT_ISSUE from the §5 prover, checked against rev3 L1870-1918 and L2006-2016:
1. Frozen `SecondEstimateStatement` was satisfied by `C = 0` (`exp(-(𝒫/0)) = 1`), so it carried no
   information. Restated with `0 < C ∧ …` (ThirdParticle.lean); `secAux_second_estimate` now also
   returns `0 < C` (its constant is `≥ 4`). Stronger statement, proof otherwise unchanged.
2. `SecondTransferStatement` / `second_transfer` (real tests `(w, l)`, level `D_*`) are deleted with
   `secondBadSet`: the start `a + qK(w)` moves continuously with `w`, so no union bound covers the
   real tests. They are replaced by the proved `SecondTransferGridStatement` / `second_transfer_grid`
   (SecondTransferAux.lean): grid tests `W = V 2^m`, `l = min(ε 2^j, b)`, `m, j ≤ N`, any positive
   truncation level, set `secondBadSetLvl`.
3. `ThirdParticleDetStatement` restated: (a) the multiplicity good events are assumed at every test
   `(w', l')` (the bad event of `MultiplicityStatement`/`MultiplicityExtStatement` already covers
   all tests at the given `ts`, scale and centre); (b) the second estimate is assumed at the grid
   tests and at the two levels `C_c' D_*` and `C_c' extSecondLevel`, where `extSecondLevel =
   L^{0.005}(F + L^{2.29-z_*} min(1, U/W))` is the paper's level in the extended range
   (L2006-2016: "Use N times the joint probability in place of the second term …"); the old
   hypothesis (level `D_*` at the real test) does not give the conclusion for `67/120 < β`, `h < 3`,
   `l < Hξ` (Bernstein term `≈ L^{1.1}` at `H = 1`, `U = R`, `l = ε`). The conclusion `thirdGood`
   at the real test is unchanged.
4. `third_particle_of_estimates` now takes `SecondTransferGridStatement`; `same_third_particle_bound`
   (frozen `ThirdParticleConclusionStatement`, unchanged) is `third_particle_of_estimates
   multiplicity_bound multiplicity_ext_bound second_transfer_grid third_particle_det`.

### 2026-12-18 — Audit of frozen statements and definition bodies since the freezes (orchestrator)

The verification script used for agent reports compared only declaration heads, so changes inside
definition bodies (`…Statement` defs) would have gone unnoticed. Replaced by
`harness/scripts/stmtcmp.py` (full definition bodies; theorem statements cut at their own depth-0
`:=`, skipping `let`/`have`/`set`). A read-only auditor compared every file at the Stage A freeze
(8b9075e) and the Stage B freeze (39871b6) with the working tree: every semantic change is logged
here or in DECISIONS; Challenge.lean is byte-identical; MainTheoremLong.lean is identical; no
definition used by the headline statements changed. Entries that were missing, added now:
- B.2.9 `VPBoundsLong`, `vp_bounds_long` moved Long/S2Law/Bounds.lean → Long/S2Law/VPBoundsLong.lean
  (7e8bff4), statements unchanged (checked verbatim); PLAN.md B.2.9 file column updated.
- B.3.3 `shift_domination` moved Long/S3Shift/Defs.lean → Long/S3Shift/Domination.lean (f55c6f2),
  statement unchanged (checked verbatim); PLAN.md B.3.3 file column updated.
- Cosmetic: A.I2.4 `vlasovFlow_measurePreserving`, `particleFlow_measurePreserving` gained type
  ascriptions on `volume` (same instance, 78269fc); A.S3.1 `disjoint_tuples_bound` renamed unused
  hypotheses `_hwm`, `_hn` (types unchanged, 62a75d3).

### 2026-12-18 — Phase 4 note: stale recorded axioms in oleans

`#print axioms CoulombCutoff.norm_kernelConv_sub_cutoffConv_le` (Infra/Potential/CutoffError) reports
`sorryAx`, although no constant reachable from it has a sorry (`sorry_leaves.py`: 0 leaves) and the
source has none. With the module system, imported theorem bodies are not visible; the axioms of a
theorem are recorded when its module is compiled, so an olean compiled against an older upstream
state keeps a stale `sorryAx`. This over-reports (never hides) sorries. Phase 4 must do a clean
full rebuild before the axiom audit of the headline theorems; until then `sorry_leaves.py` is the
reference for leaf counts.

### 2026-12-18 — §4 `BadPairProbStatement` restated (orchestrator, B.4.7)

STATEMENT_ISSUE from the §4 prover: under `PairDet` the constant `C` was shared between the event
`|v - v'| ≤ C L^σ U_r` and the bound, so `C = 0` (a null event) proved it and it could not support
`bad_pair_row_prob` (whose route uses the velocity constant produced by `bad_pair_visits`). Now
`∀ Cv : ℝ, PairDet fun N σ C e t => … ‖z.2 - z'.2‖ ≤ Cv L^σ U_r … ≤ C L^σ …`. `bad_pair_prob` is
sorried and has no consumer; nothing else changes.

### 2026-12-18 — §4 second moment: large σ (open)

The §4 prover reduced `second_moment_sums_one_colouring` for `σ ≤ κ/8` and isolated `σ > κ/8` in the
leaf `second_moment_sums_large_sigma` (H). Soft STATEMENT_ISSUE: in `IsRowGoodLong` the same `σ` is
the loss `L^σ` of the `H_D` row condition, where the paper has a fixed `L^{o(1)}`; the paper's variance
bound `D_0 L^{2σ} τ³M/m ≤ p L^{-8κ}` needs `σ < 8κ` roughly. Candidate fixes: the subpower
`min(σ, κ/8)` in that row condition, or `σ ≤ c₁` in `SecondMomentStatement` (with the consumers
`fixed_core_new` … Prop 5 checked). Decision deferred to an analysis of the σ chain (resolved below, same day).

### 2026-12-18 — §4 subpower restricted to `σ ≤ c₁` in the second moment and common-label statements (orchestrator)

A read-only lean-expert REVIEW traced σ from Prop 5: `LogCorrectionStatement` and
`log_correction_holds` do not mention σ; `fixedCore_main` uses one σ, chosen
`≤ min(σ₀, σT, c₂/8, 1/2)` with `c₂` the minimum of the `≪` exponents of the pieces of
`fixedCore_newGood`. So every consumer works with σ in `(0, c]`. Monotonicity in σ does not give the
large-σ case (`IsMaximalRowGood` is not monotone in σ). Changes:
- `SecondMomentStatement` (B.4.13): `PairFixedTimeShift fun N σ c₁ … => σ ≤ c₁ → …` (weaker);
  `conditional_second_moment` returns `c₁ = κ/8` (large σ: empty exceptional set).
  `second_moment_sums_one_colouring` gains `σ ≤ κ/8`; the leaf `second_moment_sums_large_sigma` is
  deleted.
- `PositionCommonStatement`, `VelocityCommonStatement` (B.4.12, sorried): the same guard
  `σ ≤ c₁ →` (weaker; spares their prover the `L^σ` column loss of `ActiveStatement` at large σ).
- `fixedCore_newGood` (auxiliary of B.2.1): gains `σ ≤ c₂`; `fixedCore_main` supplies it from
  `σ ≤ c₂/8`.
`IsRowGoodLong`, `NewGood`, `FixedTimeCoreStatement`, `LogCorrectionStatement` unchanged.

### 2026-12-18 — §5 `FirstEstimateStatement`, `first_estimate` moved ThirdParticle.lean → MultiplicityAux.lean (orchestrator)

Statements unchanged (checked with `stmtcmp.py` items). The multiplicity leaf `mult_net_family`
(MultiplicityAux.lean) uses the first estimate, and ThirdParticle.lean imports MultiplicityAux.lean,
so the first estimate must sit upstream for the leaf to take it as a hypothesis instead of proving
it internally. `first_estimate` is still sorried and had no consumer.

### 2026-12-18 — §4 `BadPairProbStatement` bound `L^σ` → `L^{5σ}` (orchestrator, B.4.7)

STATEMENT_ISSUE from the §4 prover after the first restatement: the event contains
`{|x - x'| ≤ 2r, |v - v'| ≤ C_v L^σ U_r}` (a visit at `s = 0`), of measure `≳ C_v³ L^{3σ} U_r³ r³`
where `g_t` is bounded below, while the bound `C L^σ U_r³ r²(r + m U_r) ≤ 2C L^σ U_r³ r³` on the
shells with `N A_* r² ≥ 1`: false for small σ. The bound now carries `L^{5σ}` (velocity window
cubed, time window `m log²N` once more); σ is an arbitrary subpower (`PairDet`: ∀ σ > 0 ∃ C), so this
matches the paper's `L^{o(1)}`. Proved (`bad_pair_prob_sub`); `bad_pair_row_prob` uses the same.

### 2026-12-18 — §7 fluctuation leaves (B.7.4–B.7.6)

`high_frequency_bound`, `pairing_bounds_sqrtN`, `pairing_sup_bounds` proved; `ball_count_bound` is
`ball_count_of_main (long_main_of_pieces log_correction_of_pieces paths_of_section5)` plus the new
leaf `BallCountAux.ball_count_initial` (binomial bound at time zero). BallCount.lean now imports
S4Pair.Assembly and S5Paths.ProofPaths, so `fluct_holds` inherits the Theorem 1 leaves (rev3
L2284-2288 uses `eq:max`: same dependency as the paper). `pairing_sup_bounds` uses the B.7.3 leaf
`Zn_sub_Yn_bound` (Repeat.lean, risk H). No statement changed (stmtcmp clean).

### 2026-12-18 — §5 `mult_net_family` proved (aux leaf takes the first estimate)

`mult_net_family` (an aux leaf of MultiplicityAux.lean, not frozen) now takes
`(hfe : FirstEstimateStatement)`; `mult_net_start := mult_net_start_of_family (mult_net_family
first_estimate)`, so `first_estimate` (frozen, sorried) is now a leaf of `paths_of_section5`. The
exponent arithmetic is the new leaf `multNet_arith` (`MultNetArithStatement`, risk M).

### 2026-12-18 — §7 `Zn_sub_Yn_bound` wired to a new statement `FluctCorrectionStatement` (orchestrator, B.7.3)

Per DECISIONS (route (a) of harness/notes/repeat_plan/PLAN.md): new `FluctCorrectionStatement`
(RepeatAux.lean), `LogCorrectionStatement` verbatim with `𝓡 := fluctRcalU g b Kε` (`-N⁻¹ ∑_{i<j}
U^Q`, `ψ = ∇_v b`), an extra `∀ Λ` and the hypotheses `IsAdjointEquation`, `AdjointC2b T Λ b`; its
proof `fluct_correction` (sorried, H) is the future ψ-generic S4Pair layer. `Zn_sub_Yn_bound`
(statement unchanged) := `zn_sub_yn_of_correction fluct_correction log_correction_of_pieces
paths_of_section5`. Repeat.lean imports S4Pair.Assembly and S5Paths.ProofPaths (no cycle).

### 2026-12-18 — §5 aux statements `MultExtStartStatement`, `MultExtFamilyStatement` restated (orchestrator-authorised, not frozen)

STATEMENT_ISSUE from the §5 prover: the window `LJ` was decoupled from the path-scale window, while
`VisitTwice` (`hv`) only bounds visits on windows satisfying `IsPathScale` (at a local start
`a + LJ' ≤ (q+1)Δ`). Both statements now quantify `∀ U H a LJ, IsPathScale … LJ → hExpo N H < 3 →
a ∈ Icc 0 T →`; `MultExtFamilyStatement` takes the group size `m t θ` and probability `p t θ` per
test (the paper's `m_k`). `mult_ext_net_of_start` now mirrors `mult_net_of_start` (local starts at
the largest window, `multExt_bad_mono`). `MultExtNetStatement` and every frozen statement unchanged.
`first_estimate` (frozen, unchanged) proved via `pathtube_win`.

### 2026-12-19 — §5 caveat on `impulse_pair_dom` (possible STATEMENT_ISSUE, B.5.9)

The prover of `impulse_below_V_det` reduced it to the per-pair leaf `impulse_pair_dom` and flagged:
the near-time case needs the near zone `|Y| ≤ (C' + 2C_e) H η` (C_e = (1+Lip)C_s, from the stop
condition) to lie inside the very-slow zone `|Y| ≤ C_c H η`, i.e. `C_c H ≥ C' + 2C_e`. The frozen
`ImpulseBelowVFixedStatement` quantifies `∀ C_c ≥ 1`, and H can be small on local scales, while
the paper takes its comparison constant large. Not reported as false. To be settled when
`impulse_pair_dom` is attempted: check whether the error of the actual relative path against the
reference flow restarted at `a` is `O(Hη)` on a window of length `L_J ≲ H` (then the zones match
for C_c large) and how `C_c` is chosen by the consumers in ProofPaths; restate with
`∃ C_c₀, ∀ C_c ≥ C_c₀` if needed.

### 2026-12-19 — §5 `impulse_pair_dom` caveat settled: aux statements restated (orchestrator, B.5.9)

Verdict of the §5 prover: the deviation of the actual path from the reference flow restarted at `a`
is `O(Hη)` (`|e_j(s)| ≤ C_e Hη`, `C_e = (1+2Lp)C_s max(T,1)`), so the near zone sits inside the
very-slow zone iff `C_c ≥ 1 + 2C_e`. Counter-scenario (global scale, `C_c = 1`, `C_s` large: a pair
at reference distance 2η kicked by fast third particles into a slow close passage) shows the
non-frozen `ImpulsePairDomStatement` and `ImpulseBelowVDetStatement` false for small `C_c`; the
frozen `ImpulseBelowVFixedStatement` (∀ C_c ≥ 1) is believed true. Restatement (authorised, both
statements written this session): `∃ Cv Ck Cdom, Cc ≤ Cv ∧ … ¬ VerySlow Z₀ Cv …`; new leaf
`SlowPartnersHalfTwoStatement` (∀ Cv ≥ Cc: partners at `C_c` with a very slow encounter at `C_v`
number ≤ `C_c ℳ/2` w.h.p.); `impulse_below_V_fixed` = marks at `C_c` + half-two at `(C_c, C_v)`.
Frozen statements unchanged.

### 2026-12-23 — unused auxiliary statements removed (orchestrator)

Removed, all unused by any theorem of the papers and none of them stated in the papers:
* A.I1.6 `ode_unique_of_logLipschitz` (Osgood), A.I6.7 `khintchine_rademacher`: sorried, no user.
* A.I5.5 `vp_solution_unique_on` and `exists_vpSolution_on_union`: superseded by the gluing of
  `Infra/VP/Glue.lean` and by `vpLong_solution_unique_on` (weighted data).
* B.2.6 `card_labelled_trees`, `card_rooted_forests`, `card_forests_le` (Cayley): the count of rev3
  §5.2 is proved through parent maps in `ConnectivityAux`, Lemma 11 through `ForestAux`.
* B.5.9 `impulse_pair_dom`, `impulse_below_V_det` and their statements: false at small comparison
  radius (analytic counterexample, `harness/notes/B.5.9-counterexample.md`); Proposition 6 uses the
  two-radius argument of `SlowDomAssembly`.
No frozen paper statement changed.

### 2026-12-23 — B.6.7 `trajectory_cluster_events`: overlap bound corrected (orchestrator)

The open leaf bounded the overlap of disjoint clusters by `N^{2k} u^{2k-1}` (term `j = 0` of the sum).
Two disjoint clusters are independent, of probability `u^{k-1}` each, so the bound is
`N^{2k} u^{2k-2}`, as printed at rev3 L2176-2180. The leaf now has this term and the sum over
`1 ≤ j < k`. `trajectory_lower_bound` keeps its statement; its deduction uses the paper's
`N² u ≪ 1` (`visitSharp_N2u_le`: `N² u ≤ N^{-1/4}`) instead of `N u ≤ 1/N`. Found by the audit
`harness/notes/audit-open-2026-12-23.md`.

### 2026-12-23 — B.I7.1 `hNegPairing_fluctElement` moved (orchestrator)

The statement is unchanged but now lives, proved, in `Long/S7Fluct/ElementPairing.lean`: its proof
uses the Fourier inversion lemmas of `PairingIdentity`, which imports `Infra/Fluct/Sobolev.lean`.

### 2026-12-23 — B.4, B.7.3: section 4 for a general observable (orchestrator)

rev3 L2228-2242 repeats the proof of Proposition 5 with `-√N d/ds⟨𝒵_N(s), b_s⟩` in place of `𝓡`.
To prove both at once, the section 4 chain (`Long/S4Pair`) is now stated for an observable.

* `PairObs` is `.score` (`ψ = ∇_v log g`) or `.adj b` (`ψ = ∇_v b`); `PairEnv` has the new last field
  `obs`; `PairSolObs … ob` is `PairSol …` together with the hypotheses on `ob` (nothing for `.score`;
  the adjoint equation and `AdjointC2b` for `.adj b`). `PairSol.toObs` gives the case `.score`.
* The statements of the chain (`PairDet`, `CapShell`, `CapStatement`, …) quantify over `ob` after
  `Kε`: each contains its former version as the case `.score`. The constants are chosen before `ob`.
* `ObsCorrectionEventually` / `obs_correction_eventually`: the assembled statement.
  `log_correction_eventually` is its instance `.score`, statement unchanged.
  `fluct_correction_eventually` is its instance `.adj b` with `max C₀ Λ` in place of `C₀`; the bounded
  difference between `-fluctDerivLong` and `fluctRcalU` is absorbed in the constant.
* `GoodSetMaximalStatement` is restricted to `t ∈ [0,T]`, the only times at which it is used. For
  `.adj b` nothing is known outside the window. `MeasGlobal.lean` and `MeasGlobalLeafAux.lean`, which
  served the times outside `[0,T]`, are removed.
* New file `S4Pair/CapCentreDiff.lean`; `cap_centre_differentiable_long` is proved.
* The files `S7Fluct/Correction{Centre,PairTotal,RowMeas,RowShell,Rows}.lean` (direct estimates for the
  adjoint observable) are kept, with the environment `.score`; the proof does not need them.

The proof of `int_R_small` is in `S4Pair/ShortAverageProof.lean` (it needs modules which import
`ShortAverage.lean`); its statement is unchanged.

### 2026-12-23 — `Solution.lean` written; correction of the release record (orchestrator)

Part A was recorded as released, but `Challenge.lean` was still the draft of 2026-12-16 and nothing in the repository
proved it: `Solution.lean` did not exist, although the harness asks for it. The library theorem
`shortMainStatement_holds` was complete and is unaffected. `Solution.lean` now proves the statement of `Challenge.lean`,
unchanged; `scripts/check-solution-text.py` compares the texts, and `scripts/audit-rev4.sh` runs it and checks the axioms.
The long manuscript has no Challenge statement of its own. `scripts/audit.sh`, `check-challenge-text.py` and
`verify-comparator.sh` come from the reference project and are not adapted to this one: Comparator has not been run.
