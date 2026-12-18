# Plan for `Zn_sub_Yn_bound` (B.7.3, `Long/S7Fluct/Repeat.lean`, risk H)

Scratch statements (all elaborate, closed by `sorry`, together with
`example : type_of% @Zn_sub_Yn_bound := zn_sub_yn_of_correction fluct_correction`):
`/tmp/claude-0/s/147997387005/scratchpad/repeatplan/RepeatPlan.lean`.

Paper: rev3 §7 L2186-2248. Adjoint equation L2186-2207; derivative identity and `U^Q` L2208-2226;
"repeat the proof of Proposition 5" L2228-2242; deduction L2242-2248. Prop 5: L668-681
(`eq:fixed` L673, `eq:transfer` L685), §4 `sec:pair` L1073-1517 (`eq:cap` L1129,
`eq:pairtotal` L1162, `eq:taylor` L1281, `eq:replace` L1308); integration "as in Section
sec:law" = the deduction of Theorem 1, L698-733.

## 1. What in S4Pair depends on `𝓡` / the score

`PairEnv` has 8 fields (ω β κ χ f g φ Kε); `PairEnv.ctx : AvgCtx` hard-codes `ψ := score e.g`.
Stage A `AvgCtx`, `UQ`, `pairwiseSum` are generic in `ψ`. All of §3 (S3Shift: shift map,
Jacobian, change of variables) uses only `g`, never `ψ`; the paper says the same ("The change of
variables and its Jacobian estimate still use g_s", L2231).

ψ-free S4Pair statements (reusable verbatim, 19): `ResStatement`, `EachStatement`,
`VisitLongStatement`, `BadPairVisitsStatement`, `BadPairProbStatement` (ctx only via `relPos`),
`BadPairsCountStatement`, `YRowsStatement`, `BiEiStatement`, `YFarStatement`,
`RstarRowStatement`, `EiSplitStatement`, `BiSumFarStatement`, `BiSqDivStatement`,
`BiSqCoreStatement`, `BiMidStatement`, `MidSqStatement`, `BiMajorantStatement`, `BiSqStatement`,
`ADiffTlStatement`.

ψ-dependent statements (27, through `ctx`, `primP`, `primB`, `UEps`, `UDiff`, `Iint`, `Zstar`,
`T1of`, `taylorRHS`, `DPairForm`, `shellVisit`, and everything built on them: `gP hP Hvis Vvis
rowS weight P0 Pfull Rlong ...`): `ADiff`, `ADiffP`, `ADiffBound`, `Active`, `RowGoodExists`,
`ActivePair`, `ShellGrad`, `LogRMeasurable`, `ExtraDiffAe`, `FixedTimeCore`, `Cap` (+shell),
`PositionCommon`, `VelocityCommon`, `CLPosRep`, `CLVelRep`, `CLVelRes`, `PairTotal`,
`PairTotalDataPB`, `PairTotalDataU`, `RowsAbs`, `GoodSetMaximal`, `Rowg`, `SecondMoment`,
`ShortAverage`, `Replace`, `T1Bound`, `WeightDeriv` (all `...Statement`).

Genuinely score-specific proof steps (everything else uses only bounds on `ψ`, `Dψ`, centring):
* `capEnv_facts`: `‖ψ‖ + ‖Dψ‖ ≤ Cs σ N^σ` and joint differentiability of `score g` on the window
  (for `ψ = ∇_v b`: `≤ Λ`, and C4 below);
* `pairtotal_data_U`: `g |ψ|² ≲ W` (for `∇_v b`: `≤ Λ² g`, easier);
* `taylor_identity` (`𝔇_0 log g = 0`; for `ℓ = b`: C5 below, uses `𝔇_0 b = -A(x)` and C3);
* `replace_bound` (`canonical_decomposition`; for `b`: C2 below, immediate from B.7.2);
* `longRcal`, `longRcal_poly_bound`, `measurable_longRcal_clamp`, `T1` (`log g`).
* Paper's extra cost (L2236-2241): the centring projections of `U^Q` with `∫ g ψ dv ≠ 0` on a
  shell (`O(a)`) and for the outer kernel (orthogonal projection). The existing generic
  `capGrad_gen`, `capCentre_gen`, `capAux_centring`, `capAux_projSecond_lip`,
  `capAux_projSecond_x_part` (CapAux) do not use `∫ g ψ dv = 0`; the outer-kernel operator bound
  (SecondMoment / ShortAverage chain) must be checked for that when generalised.

## 2. Route

* (b) reduction to frozen Prop-5 statements: impossible. No density makes `∇_v b` a score with the
  same `μ = g dz` (`b` is not transported: `𝔇_0 b = -A ≠ 0`), and `Identity.lean` (B.7.2) only
  gives the derivative identity `|d - N⁻¹ ∑_{i<j} U^{K_ε}| ≤ C`, no reduction.
* (c) a parallel chain in S7Fluct: duplicates ~40 files of S4Pair; rejected.
* (a) RECOMMENDED: a ψ-generic layer of the S4Pair chain, with the existing score chain and the
  new fluctuation chain as two instances. Design (do not add a field to `PairEnv`: anonymous
  constructors do not fill default fields, checked in a scratch file, and `⟨ω, β, κ, χ, f,
  referenceDensity .., φ, Kε⟩` occurs 131 times in 36 files):
  - `PairEnv.ctxψ (e : PairEnv) (ψ : ℝ → Phase → Pos) : AvgCtx := {e.ctx with ψ := ψ}`, and a
    ψ-parameterised twin `fooψ e ψ ...` of each ψ-dependent def (~20), with
    `foo e ... = fooψ e (score e.g) ...` by `rfl`;
  - a hypothesis bundle `PsiAdm e ψ ℓ a c Cs σ` (joint differentiability of `ψ` on
    `(-1, T+1) × Phase`, `C¹` in `z`, `‖ψ‖ + ‖Dψ‖ ≤ Cs σ N^σ`, `g|ψ|² ≤ K⟨v⟩^{-n}`; H1: Taylor
    identity for `T_1` with `ℓ`; H2: `|𝓡(Z̃) + N⁻¹∑U^{K_ε}(Z̃)| ≤ C N^σ`), where
    `𝓡(t, Z) = -∑_i (ψ(z_i)·ΔF_i + a_t(x_i)) + c(t)` (score: `a = c = 0`; fluct: `a = -A`,
    `c = -N ∫ A f`);
  - generic twins of the 27 statements, a generic assembly `log_correction_generic`, and two
    instances: `LogCorrectionStatement` (unchanged, frozen) and `FluctCorrectionStatement`
    (new, = A1 below).
  Cost: no frozen statement changes; ~20 twin defs + 27 generic statements (+3 glue). Best done
  before the remaining 21 open S4Pair leaves are closed (each is then proven once, generically),
  but S4Pair is being edited concurrently, so this is a main-session scheduling decision; the
  mechanical alternative is to generalise after the leaves close (replace `score e.g` by `ψ`,
  bound extraction by `PsiAdm` fields).

## 3. Decomposition (statements in RepeatPlan.lean)

Part A (Repeat-level analogue of Prop 5)
| name | statement | risk | paper | reuses |
|---|---|---|---|---|
| `fluctRcalU` (def) | `-(N⁻¹ * pairwiseSum (UQ (vlasovMeasure g t) (vGrad b t) Kε) Z)` | - | L2216-2226 | `UQ`, `pairwiseSum` |
| `FluctCorrectionBad` (def) | `LogCorrectionBad` with `fluctRcalU` | - | L673 | |
| `FluctCorrectionStatement` (def) | `LogCorrectionStatement` with `𝓡 := fluctRcalU g b K_ε`, datum `LongData`, `∀ C₀ Λ` before `∃ C c₁ k N₀ cR CR`, then `∀ f φ, LongSolution → ∀ b, IsAdjointEquation → AdjointC2b T Λ b → ∀ N Kε` | - | L2228-2242 | |
| A1 `fluct_correction` | `FluctCorrectionStatement` | H | L2228-2242, L1073-1517 | generic layer (Part D) + C1-C5 |

Part B (deduction, L2242-2248)
| name | content | risk | reuses |
|---|---|---|---|
| B1 `adjointFamily_uniform_c2b` | `b t ζ` agrees on `(-1, T+1)` with `bt`, `IsAdjointSolution`, `AdjointC2b T Cad bt`, `Cad` uniform | L | `adjoint_bounds` (Λ = 1), `adjoint_unique` |
| B2 `fluct_pairing_sub_eq` | `⟨𝒵(t) - 𝒴(t), ζ⟩ = N^{-1/2}(G(t) - G(0))`, `G(u) = fluctSum f bt u (Φ u Z₀)` | L | `terminal`, `Φ 0 = id` (`long_facts`) |
| B3 `fluctSum_traj_deriv` | `HasDerivAt G d s`, `|d + fluctRcalU| ≤ C` on `[0, T]` | L | `fluct_derivative_identity_long` (B.7.2), group law `IsParticleFlow.long_facts` |
| B4 `fluctRcalU_poly_bound` | `|fluctRcalU| ≤ C N³` (`β ≤ 14/25`) | L | `abs_hQ_le`, `cap_cutoffKernel_norm_le` |
| B5 `fluct_increment_core` | two-sided integration off exceptional times | L | `sub_le_of_exceptional_times` twice (g = ±G, q = ∓P) |
| B6 `zn_sub_yn_of_correction` | `FluctCorrectionStatement → type_of% Zn_sub_Yn_bound` | M | template `long_clause_one`: `long_deduction` clause 1 (B := its C, A := B + 2), `transfer_g`, `exceptional_times_small`, `occupation_prob_le`, `occupation_of_near`, `measurable_logRatio_prod`, `initialLaw_absolutelyContinuous_long`, `tendsto_rpow_mul_exp_neg_pLong`, `measure_biUnion_le_card_mul`, small-N trivial bound via `IsAdjointFamily.abs_le` |
Then `Zn_sub_Yn_bound := zn_sub_yn_of_correction fluct_correction`.

Part C (fluctuation inputs to the generic chain = the `PsiAdm` fields for `ψ = ∇_v b`)
| name | content | risk | paper | reuses |
|---|---|---|---|---|
| `fluctDerivLong` (def) | `∑_i (⟨∇_v b(z_i), ΔF_i⟩ - A(x_i)) + N ∫ A dμ^f` | - | L2217-2220 | |
| C1 `hasDNDerivAt_fluctDerivLong` | explicit derivative of `fluctSum` | M | L2208-2220 | `AdjointInput.hasDerivAt_along`, transport of `f` |
| C2 `fluctDerivLong_add_RcalU_le` | `|fluctDerivLong + fluctRcalU| ≤ C` at every `Z` (= H2, `eq:replace`) | L | L2220-2226 | C1, B.7.2, uniqueness of derivatives |
| C3 `vGrad_hasDerivAt_along` | `d/du ψ_u(φ_{u,s} z) = -∇_x b_s(z)` at `u = s` (`𝔇_0 ψ = -∇_x b`) | M | L2232-2233 | `AdjointInput.hasDerivAt_along`, `src_c2`, `char_c2`, `flow_fderiv_hasDerivAt` |
| C4 `vGrad_differentiableAt_window` | `(s, z) ↦ ∇_v b_s(z)` differentiable at every point of the window | M | (implicit) | C3, `IsVlasovCharacteristic.comp`, `hasFDerivAt_uncurry_of_hasDerivAt_fst` (Infra/Flow/JointC2), `IsVlasovCharacteristic.contDiff_one_initial` |
| `T1fluct`, `quadFluct` (defs) | `eq:taylor` with `ℓ = b`; quadratic remainder | - | L1281, L2231 | |
| C5 `fluct_taylor_identity` | `d/ds T_1 = fluctDerivLong(Z) - fluctDerivLong(Z̃) + quad` (the `-A(x_i)` cancel since `x̃_i = x_i`) | M | L1281-1300, L2231-2234 | C3, C4, b jointly C¹ |
Hand-checked: with `d_i = ṽ_i - v_i`, `e_i = ṽ_i' - E(x_i)`,
`d/ds T_1,i = ψ(z_i)·ΔF_i - ψ(z̃_i)·ΔF_i + ((D_vψ)e_i - (D_xψ)d_i)·d_i`.

Regularity gap and its resolution: `IsAdjointEquation`/`AdjointC2b` give `b` jointly `C¹` and
`C²` per time only; joint continuity of `∇²b` (and of `∇A` in time) is not available.
* C3 avoids both: for `z_h = z + h(0, e)`, `m(u) = b_u(φ_{u,s} z_h) - b_u(φ_{u,s} z)` has
  `|m'| ≤ ‖∇A‖ |X_h - X| ≤ C |h| |u - s|`, so `G(u) = ∇b_u(φ_{u,s}z) ∇φ_{u,s}(z)(0,e) = G(s) +
  O(|u - s|²)`; and `∇φ_{u,s}(z)(0,e) = ((u-s)e, e) + o(u - s)`.
* C4: pull back by the flow, `ψ̂(u, y) = ψ(u, φ_{u,0} y)`: continuous time partial
  `-∇_x b(u, φ_{u,0} y)` plus differentiability in `y` at the point gives joint
  differentiability (`hasFDerivAt_uncurry_of_hasDerivAt_fst`, already proven), then compose with
  the `C¹` map `(u, w) ↦ (u, φ_{0,u} w)`. Joint differentiability then holds everywhere, exactly
  as for the score in `capEnv_facts`, so `extraDiff_ae_along_flow` needs no new null-set
  argument (Rademacher, `LipschitzOnWith.ae_differentiableWithinAt`, is not needed; it would not
  suffice anyway, the shifted paths `z̃_i(s)` being null curves).

Part D (generic layer): ~20 twin defs, 27 generic statements, `log_correction_generic`, 2
instance lemmas. Risks: mechanical (L) except the projection terms of the generic Cap/PairTotal
and the outer-kernel operator bound (M), and the generic `FixedTimeCore` / `ExtraDiffAe` with
`a`, `c` terms (M).

## 4. Counts and risks

New in S7Fluct: 12 lemmas (A1; B1-B6; C1-C5) + 7 defs. A1 is H and is the generic S4Pair layer
(Part D). B6, C1, C3, C4, C5 are M; B1-B5, C2 are L.

## 5. Statements

No frozen statement needs restating. `Zn_sub_Yn_bound`: no STATEMENT_ISSUE. Checked:
* `IsAdjointFamily` gives only `∃ Λ, AdjointC2b`; B1 replaces `b t ζ` by `adjoint_bounds`' `bt`
  (Λ-bound `C·1` uniform), equal on `(-1, T+1)` by `adjoint_unique`, so `C` is uniform in `t, ζ`;
* `t = 0`: both pairings coincide; small `N`: deterministic bound (`IsAdjointFamily.abs_le`);
* outer measure `initialLaw` on a possibly non-measurable set: as in `long_clause_one`;
* the centring by `f` (in `fluctPairing`) vs `μ = g dz` (in `U`) is absorbed in the `O(1)` of the
  frozen B.7.2 (correctness of B.7.2 itself not re-checked here).
New statements to be added by the main session: `FluctCorrectionStatement` (+ the two defs) and,
for route (a), the generic twins of the 27 ψ-dependent S4Pair statements (additions, no change
to frozen text).

## 6. Deviations from the paper

* `𝓡` is taken as `-N⁻¹ ∑ U^{K_ε}` (the paper's `-√N d/ds⟨𝒵, b⟩`), the `O(1)` difference being
  handled outside the fixed-time statement (B3/C2); equivalent up to the `C·A·p` slack.
* `𝔇_0 ψ = -∇_x b` is proven along characteristics via a difference-quotient argument and joint
  differentiability via the flow pull-back (paper: one line, L2232-2233).
* Constants of `FluctCorrectionStatement` depend on `Λ` (paper: implicit).
