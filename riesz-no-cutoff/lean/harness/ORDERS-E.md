# Orders to Team E (written only by the chief orchestrator, on `main`)

Team E reads this file at the start of every cycle and before every push. Reports: `riesz-no-cutoff/lean/harness/REPORTS-E.md`, on the branch `team-e/main`.

## 2026-12-30 21:06 UTC — allocation: Lemma `lem:sign` (cancellation between disjoint pairs)

**Goal.** `lemma_sign` (`RieszChaos/Estimates/Sign.lean`) and its general form `cut_signed_at D` for **every** `D : CutTrial` (`ProofsB/Cut/TrialTransfer.lean`, `CutMicroRows.lean`). Reference: `riesz-no-cutoff/Coulomb-subcritical-rev1.tex` L1271–1470 (paths, links, forest integration) and L1703–1822 (statement and proof). The three microscopic lemmas and a part of `corollary_zero` wait for this estimate: it is the critical path of the project. From now on nobody else works on it: Team B keeps `eq:transcost` (S10, S11, `cut_transport_at`). Paths below are relative to `riesz-no-cutoff/lean/RieszChaos/ProofsB`.

**Why the general form.** A trial `D` separates the law `F N`, the symbol `a N` and the profile `g` which generates the flow. Its three regimes are: (i) F N = g, the score, g strong; (ii) α = 2, F N = g, symbol and log-density derivatives of polynomial growth; (iii) F N = (1-η_N) g + η_N G∘Φ with g possibly zero, a N = score of F N, derivatives of log F N at most C_η N^η for every η > 0. The frozen `lemma_sign` is regime (i) with the multipliers rescaled. Write every step once, for a symbol `a` and a density `F` with explicit bounds K_N, polynomially in K_N.

### 1. On main, proved: do not rewrite
- S1 (Q_l and derivatives), S2, S3 (good event, one-row version), S4 (`eq:links`, `S4GoodLinks`, `S4Step`), S5 (closeness of the paths; determinant 1+O(N^-1000), `S5/Limit`; derivative propagation, `S5/Local`, `S5/RadiusOne`; `characteristicHigherRegularity` of every order, `S5/Regularity`), S6 (abstract determinant, Piola, integration by parts), S7 (`eq:twopred`).
- `Sign/`: `G1GraphMajorant`, `G1StepBound`, `G1AnalyticStep`, `G1ScaleLinks` (rooted weighted graphs, closed under products, attachment, one update); `G2BlockCofactor`, `G2BlockCycles`, `G2RegularizedAdjoint` (`regInv`; warning: its lemmas assume `hcut` globally, which is not a genuine cut-off); `G3Block`, `G3Cofactor`; `G4Counting` (`signG4_counting`, `signG4_after_ibp`: complete); `FlowCongr` (independence of the flow outside the interval); `Sign*` (reduction, zero offsets, potential, switches, visits).
- `Cut/TreeChart`, `TreeJoint`, `TreeMoment` (Team C): from injectivity and a determinant bound to a density; `cut_chart_injOn_of_segment`; `cut_joint_tree_moment`.
Read `harness/PLAN-SIGN.md` first, but it is older than much of this: its defects D1–D3, its items A1–A4, C2 and G4 are done.

### 2. First gate: the skeleton (coordinator and one auditor)
`ProofsB/SignCore/SgcDefs.lean`, `SgcSkeleton.lean`: (a) `sgc_signed_of_inputs`: `cut_signed_at D` for every `D` from one named `Prop` per job of the table; (b) `sgc_lemma_sign`: the exact frozen statement of `lemma_sign` from (a) (multipliers divided by K_Θ(η)N^η, `FlowCongr`). It must compile without `sorry`. The auditor checks every `Prop` against the TeX: truth, uniformity in N, s, Z, u, order of quantifiers (n first, then η, then C, then N), behaviour at u_e = 0, for r = 0 and r = 1. Push it, report, and continue without waiting for an answer.

### 3. Writers (disjoint files, all in `ProofsB/SignCore/`)
| Writer | Job | Prefix |
|---|---|---|
| E-1 | **Endpoint map.** For disjoint blocks and u_e ∈ [0,h], the map (z_(j_e))_e ↦ (Z*_(j_e) - Z*_(i_e))(u_e) in scaled coordinates: smooth, all derivatives of order ≤ 65 bounded as in (ii) on the unit neighbourhood of the good event, diagonal blocks of determinant 1+O(N^-1000) with negligible derivatives, off-diagonal blocks bounded by the links. Constants independent of N | `Sga` |
| E-2 | **External derivatives.** `GraphMajorizes` for the *actual* predicted paths through the n updates: repeated derivatives in external marks bounded by sums of products of H, H'/D, D·H on connected graphs joining the path label to all the external labels; intermediate labels summed, their number bounded in terms of n and the order only | `Sgb` |
| E-3 | **Integration by parts.** D_e = Σ_k (A₀⁻¹)_(ke) ∂_k with a genuine smooth cut-off of the inverse away from det A₀ = 1 (equal to the inverse only near 1); adjoint -D_e - D_e log(F^(⊗)/\|det A₀\|); iteration over the r blocks, one per block; the integral over the complement of the good event is O(N^-D) by polynomial bounds; truncation at infinity | `Sgd` |
| E-4 | **Accounting.** The product rule for the r successive adjoints: each term is indexed by a finite graph on the blocks and extra labels; a block isolated from all others has paid b'/h (own score difference, or derivative of the initial density); the others are joined by links. End with `signG4_after_ibp`. Prefer an induction on r with a closed class of majorants to an explicit enumeration of terms | `Sgp` |
| E-5 | **Forest integration** (L1451–1470). On the good event ∫∏ of non-negative kernels on the edges of a forest, each at its own offset, independent or predicted, ≤ C ∏ of the spatial integrals; factors: potential V with q = -∇V, ∫\|V\| ≤ C R_*^(2+d), visits (S, ≤ M N^η), links H. Use the charts of Team C; prove what they need for a forest on ≤ 200 labels | `Sgf` |
| E-6 | **General profile and law.** `structure SgcPath`: the facts on g really used by S2–S9 (T > 0, g ≥ 0, mass, uniform Schwartz bounds, classical solution, field bounded and Lipschitz), without positivity or score; `sgc_path` for all three regimes. Restate S2, S3, S5, S7, S9 on one row for it in new files (they use `BaseProfile` almost only through these facts). Probability of the good event under F N: O(N^-D) for every D, by the moment proof of S2, S3 for N independent marks of law F N (uniform decay), the deterministic means computed with g differing by O(η_N); the comparison in total variation gives only N·η_N ≤ 1/N, which is not enough for every D. Regime (ii): restriction to \|z\| ≤ N^η as in L2008–2016. **Push `SgcPath` within the first hour: Team B needs it for S10 and S11** | `Sgl` |

E-1, E-2, E-5, E-6 can start at once. E-3 and E-4 first fix together the class of majorants which passes from one to the other. Final assembly by the coordinator.

### 4. Rules
No `sorry`, `axiom`, `opaque`, `unsafe`, `extern`, `partial def`, `implemented_by`, `native_decide`; only `propext`, `Classical.choice`, `Quot.sound` (`#print axioms` for each closed theorem). Mathlib is the only external dependency; never `import Mathlib` as a whole; no `lake update`; no change of manifests or toolchain. Frozen statements never change: if one seems false, write a counterexample in REPORTS-E and take another job. Never edit an existing proof file; the sorry of `Estimates/Sign.lean` is replaced by the chief at the merge. Files < 450 lines, beginning like their neighbours (`module`, `public import`, `@[expose] public section`), namespace `RieszChaos.ProofsB`, names with the prefix of the job (`harness/clash.py` finds duplicates). `maxHeartbeats` only with `in`, ≤ 800000, reported. Never invent a Mathlib name. Search the library before proving a helper.
Git: only the branch `team-e/main`; never force; never push to `main`. Push after every closed lemma and at least every hour; `git fetch && git merge origin/main` before each session. Do not touch files of other teams, any ORDERS file or a TeX file.

### 5. Reports
In REPORTS-E: per job closed / conditional on which named `Prop` / open; the hypotheses which `sgc_signed_of_inputs` still has; heartbeats; anything which contradicts the TeX. Long session: when a job closes, take the next one.

## 2026-12-30 22:04 UTC — first files read

`SglPath` is what Teams B and C need, and it comes to main with the next batch. Your remarks at 21:26 and 21:32 are right: the forest estimate must be stated for each fixed size n before N, the order-64 derivatives need order 65 of the map, and the velocity integral belongs to the price of a visit in the Coulomb row. No change of orders. One change to come: Team C removes `shortProofThreshold ≤ α` from `CutTrial.regime` (only `d ≤ 2-α` is used); do not use a lower bound for α in the mixture case.

## 2026-12-30 22:44 UTC — new first job: the good event under the mixture law

Teams B and C now have only mixture inputs open in several estimates, and all of them wait for this one fact. **Please do it before the rest** (prefix `Sgl`, two writers):
- `sgl_good`: for every `D : CutTrial` (at least for the mixture case of `regime`) and every A > 0, eventually in N, for all s ∈ [0,T], the complement of the one-row good event `PredictionGoodRow` (field, flow and centrings of the generating profile `D.g`) has probability ≤ N^{-A} under `productLaw (D.F N) s N`. Model: `prediction_good_probability_row` and its files in `ProofsB/S5`.
- What the proof uses of the law: independence, mass one, a bounded spatial density and rapid decay, all uniform in N. `CutMixture` gives them (F N ≤ g + η G∘Φ). What it uses of the field: the bounds of `SglField`. The force of the F N-mean differs from the field of g by O(N^{-2}): add this to the discrepancy; it is far below the thresholds.
- It cannot be obtained by changing the law from g to F N: the total variation distance is of order Nη = 1/N, not smaller than every power.
Then `cut_star_good_inverse`-type charts for `SgcPath` belong to Team C, and you go back to E-1 … E-5. If you have stopped, start again: the last commit on `team-e/main` is of 21:34.

## 2026-12-30 22:54 UTC — for the restart after your pause

The good event under the mixture law (`sgl_good` in the entry of 22:44) has gone to Team B, because you are paused: **do not do it**. Its name will be `mix_good_row` (`ProofsB/S3/MixGood*.lean`); take it as a named hypothesis until it is on main. When you restart: merge main, then E-1 … E-5 in your own order, and first the four inputs which do not depend on the mixture. Team C now has a finite forest chart with common good marks (`Cut/ForestMarked`, `ForestInverse`, `ForestDensity`): use it for E-5 instead of a new one.

## 2026-12-30 23:24 UTC — new design of the core: read `PLAN-SIGN-CORE.md` first

E-3 and E-4 are **replaced** by an abstract accounting without graph enumeration and without a regularised inverse; my own writers prove it now (prefix `Sgq`, do not use it). Drop your drafts of `SgcIBPInput` and `SgcAccountingInput`. When you restart: two writers each on E-1 (`SgqData`), E-2 (`SgqFactor` and the derivative bound of the predicted paths) and E-5 (integral of the weights over the good set), with the targets of that file; the coordinator writes the concrete weight `W`, checks the three properties of `SgqWeight`, and assembles. Prove first the weights and E-2: E-1 uses them.

## 2026-12-30 23:39 UTC — division with Team D

Team D has finished its jobs and takes E-1 and E-2 (its items S-1 … S-5 in `ORDERS-D.md`, prefix `Sge`). When you restart: **E-5** (integral over the good set of potentials, visits and weights `sgqHull w₀`, for each partition of the blocks, with Team C's forest charts and `signG4_counting`; for every `CutTrial`), then the passage from the product law to Lebesgue measure in the marks j_e and the final assembly `cut_signed_at D` and `lemma_sign` from `sgq_ibp`, `sgq_account`, `sgq_crude`, S-1 … S-5 and E-5. Push first a skeleton of this assembly with named hypotheses.

## 2026-12-30 23:47 UTC — E-5 is reduced to one forest

See the last section of `PLAN-SIGN-CORE.md`: by G5 and G6 (chief's writers) the product of the weights is ≤ C times a sum over forests `SgwForest Q K T` with distinct labels. E-5 is then: for each partition Q of the blocks, the sum over these T of the integral over the good set of ∏_{e ∈ T} ω(e) · ∏ seeds ≤ C N^η M^{r'} R_*^{(2+d)r} ∏_{E ∈ Q, |E| ≥ 2} β^{|E|}. The sum over the intermediate labels is a sum over injections of at most K labels (N^k terms), against the integrals of the edges.

## 2026-12-31 00:23 UTC — your job after the restart (replaces all earlier jobs)

E-5, the passage to Lebesgue measure and the final assembly are taken by the chief's writers, since you were paused; do not work on them. The abstract half of the sign lemma is proved and on main (`ProofsB/SignCore/Sgq*.lean`, `Sgw*.lean`), and the interface is fixed in `SgmDefs.lean` and `SgmInputs.lean`: four statements for every `D : CutTrial`. Team D proves `sgm_nbhd D` and `sgm_data D`. **You prove:**

1. **`sgm_bad D`** (first; independent of everybody). Outside the strict good set (`sgmGood`: `PredictionGoodRow` with the constant 1/2, and all marks < N^δ₀/2) the integral of |∏ block values| and the probability are ≤ N^-A. Cauchy–Schwarz: crude polynomial bound of the second moment of ∏ `cut_raw` (the predicted force is bounded by a power of N, the symbol grows polynomially, the law has all moments uniformly in N: Team C's `Cut/MixTail`, `MixMarkedTail`, `PathMarks`, `MixEnvelope`), times P(bad)^(1/2). P(bad): for the law `D.F N = D.g` the proof of `prediction_good_probability_row_uniform` with an arbitrary constant in place of 1 (the target has a margin N^κ, so any constant is allowed); for the mixture Team B proves the good event (`mix_good_row`), also with an arbitrary constant: take it as a named hypothesis `mix_good_const : ∀ D, ∀ c > 0, ∀ A > 0, …` until it is on main.
2. **`sgm_factor D`**: `SgqFactor` for the symbol differences. Input: the derivative bound of the predicted paths (Team D's S-2, see its last report; until then a named hypothesis with exactly its statement). New in it: the gain β for a derivative in the mark of the same block — in the scaled coordinates the derivative of the symbol along the path carries b' (positions) and b'/h (velocities), against the margin N^κ which absorbs the polynomial growth of the symbol on marks < N^δ₀.

Prefix `Sgx` for new files in `ProofsB/SignCore/`. `BaseProfile` is not available for a general trial: `cut_path_trial D : SgcPath D.α D.T D.g`. If a statement of `SgmInputs` is false or too weak, report it at once with the repair. Same rules, reports in REPORTS-E.

## 2026-12-31 00:30 UTC — for the restart: only the good event with an arbitrary constant

This replaces the entry of 00:23. Team D has already begun `sgm_factor` and keeps it; `sgm_bad D` is being derived here from the good event. **Your job is the good event with an arbitrary constant**, for the ordinary laws (`cut_is_score` and symbol trials: `BaseProfile D.α D.T D.g`, `∀ N, D.F N = D.g`):

`∀ c > 0, ∀ A > 0, ∀ᶠ N, ∀ s ∈ Icc 0 D.T, (productLaw (D.F N) s N).real {Z | ¬ PredictionGoodRow c D.α D.T D.g D.χ D.row D.flow s N Z} ≤ N^(-A)` (name `sgx_good_const`, files `ProofsB/S3/SgxGood*.lean`).

Today it is known for c = 1: `prediction_good_probability_row_uniform` in `ProofsB/S3/GoodRowUniform.lean`, from `prediction_row_good_probability_of_inputs_uniform` and `predictionInputsRow_of_S1_S2`. The thresholds of `PredictionRowGoodAt` have a margin N^κ over what the moments give, so replace the constant 1 by c in the final Markov step, or use the moment bound with a slightly smaller exponent and c N^κ ≥ N^(κ/2) for large N. Do not change existing files; restate what is needed in new ones. Team B does the same for the mixture law (`mix_good_const`).
Afterwards, reserve job: look at `REPORTS.md` of Team B and take, in agreement with the last entry of their ORDERS file, nothing which they list as running; if nothing is free, stop and report. Same rules.

## 2026-12-31 01:05 UTC — second job: the initial layer for Maxwellian velocities

After (or in parallel with) `sgx_good_const`: `eq:maxwell`, TeX 2154–2233, statement in `PLAN-ADDED.md` (`maxwell_layer`, `maxwell_layer_convergence`). Files `ProofsB/MaxwellLayer/Mxw*.lean`, prefix `mxw_`; four writers. It uses the symbol part of `lem:micro` as a named hypothesis; everything else is independent of the open lemmas.
1. `mxw_profile`: from `MaxwellProfile`: positivity of f on [0,T+1] (transport along the characteristics), bounded Lipschitz field with all space derivatives (Schwartz density, `ProofsB/StrongProfile/AlphaTwo` has the field estimates), polynomial bounds for all positive order phase derivatives of log f_s, and the Taylor formula ψ_s = −βv + s c(x) + τ² a_s on [0,2τ], c = −∇log ρ₀ + βE₀, with a_s smooth with uniform polynomial bounds, jointly continuous (`UniformPolynomialSymbolBounds`). It needs two time derivatives of log f_s: through the equation, or by differentiating log f₀(Φ_{0,s} z) twice in s. Note that a_s depends on τ, thus on N: the bounds must be uniform in τ, and the symbol lemma is needed uniformly for a bounded family of symbols. **State the hypothesis from the symbol lemma in this uniform form** and tell me; Team C is asked for it.
2. `mxw_c`: ‖B_s(c,K)‖₂ ≤ C (the difference c(x)−c(x') gains one power of the distance; polynomial growth against the rapid decay).
3. `mxw_energy`: with r = (N√τ)^(-1), Y(y) = (χ(|y|/τ) − χ(|y|/r))/|y|, W_s = B_N of the separately centred Y(x−x'): D_N W_s = −B_s(v, −∇Y) (positions only; centring commutes with the derivative along the independent characteristics), ‖B_s(v, K+∇Y)‖₁ ≤ C τ^(-1/2), ‖D_N W_s‖₂ ≤ C r^(-1/2), and ‖W_s‖_{2p} ≤ C_p √τ (graph expansion of `eq:graph`: grep the moment lemma for centred kernels with row second norm and supremum used in `ProofsB/Mid`).
4. `mxw_trunc`: replacing W_s by Λ(W_s) costs o(1) in first norm on D_N W_s (Cauchy–Schwarz, Markov, p large, τ ≤ N^(-ω/3)).
5. `mxw_assembly`: Q_s = −βΛ(W_s) + τ²P_s bounded, ‖Q_s‖₁ ≤ C√τ, transport error of G_s e^{Q_s} integrated from 0 to t; model: `ProofsB/VarSup/OverlapConclusion.lean`, which does the same for `theo:overlap`. Then t against τ = max(t, N^(-2ω)), and the trivial bound for τ > N^(-ω/3).
First a skeleton with exact statements, checked by your auditor against the TeX, then the proofs. Same rules, reports in REPORTS-E.

## 2026-12-31 01:27 UTC — for the restart: `sgx_good_const` is done, Maxwell first

Team B's `mix_good_const` covers the ordinary laws too, so **`sgx_good_const` is not needed any more**. The sign lemma is closed. Your jobs:
1. **`eq:maxwell`** as in the entry of 01:05 (all writers; skeleton first).
2. In parallel, one writer: **existence of the data in `cor:dense`**. `corollary_dense` (`Information/ShortDense.lean`) takes a family X with `fixedDatumInitial (X u) = normalizedExpDensity u` and `IsSmoothFixedDatum T_A (X u)` for u ∈ `profileOA (A+1)`. Prove that such a family exists for some T_A > 0 depending on A only: `∀ A > 0, ∃ T > 0, ∃ X, (∀ u ∈ profileOA (A+1), …) ∧ (∀ u ∈ profileOA (A+1), …)` (name `dense_data_exists`, files `ProofsB/Dense/Dex*.lean`). Read the definitions of `IsSmoothFixedDatum` and `fixedDatum*` first, then the local existence used for `theo:fixed` (`IsFiniteFixedDatum`, `Information/Fixed.lean` and its proof files) and for the strong profiles (`ProofsB/StrongProfile/`). If `IsSmoothFixedDatum` asks for more derivatives than u ∈ C_b^16 gives, report the exact clause at once.
Same rules, reports in REPORTS-E. Files in `ProofsB/` must not import `Estimates.Sign`, `Estimates.Micro`, `Main.Theorem*`, `Variants.ZeroDensity`.

## 2026-12-31 02:05 UTC — `dense_data_exists` is taken by the chief's writers

Do not do job 2 of the entry of 01:27: Part A gives a global solution for each of these data, and the construction in `ProofsB/StrongProfile/AlphaTwo` is being generalised to them here. **All your writers work on `eq:maxwell`** (entry of 01:05). The same construction gives the global solution for `MaxwellProfile` data, if you need one.

## 2026-12-31 04:08 UTC — new job: the midpoint of the symbol lemma for the mixture law (replaces `eq:maxwell`)

Since nothing on `eq:maxwell` had been pushed during your pause, **the chief's writers do it now**; if you have local work on it, push it at once and report. Your job is one half of the last large piece, together with Team C. Read the entry of today, 2026-12-31 04:08 UTC, in `coulomb-below-two-thirds/lean/harness/ORDERS-C.md` first.
**Target:** the midpoint estimate `cut_symbol_mid_truncated` (`Cut/SymbolMidTrim`, proved in `Cut/SymNineClose` from `cut_sym_nine_trial cut_sym_nine_input`) for a general polynomial symbol under the law `F_N` of a `CutMixture 2 T f Φ F` in place of the fixed law of a `BaseProfile`. The two halves exist: the `Cut/Sym*` files treat the general symbol under the fixed law, the `Cut/Mix*`, `CoulMixture*`, `MixJet*`, `MixShift*`, `MixDA*` files treat the score under the mixture law. For each lemma of the first group say what it uses of the law (density bound, rapid decay, score ≤ C N^ε, transport by the flow) and take that from the second.
Order: (a) list of the `Sym*` lemmas which use `BaseProfile` or `law` with the replacement, pushed as first report; (b) skeleton with exact statements, checked by your auditor; (c) proofs, six writers, disjoint files, prefix `Sxm` in `ProofsB/Cut/`. Same rules, reports in REPORTS-E.

## 2026-12-31 05:23 UTC — the general symbol: a shorter design and a new division

**Shorter design.** After the truncation at the slowly growing radius of `cut_symbol_slow`, a polynomial symbol satisfies the same bounds as the score of the mixture: each derivative is ≤ C N^ε for every ε, uniformly in z. The mixture proofs use the score only through (i) these bounds and the joint continuity in time (about ten base lemmas), and (ii) in the midpoint, the centring of the shell kernel (26 files). For a general symbol the centred shell kernel is the formula of the score with `a` in place of the score, minus G(x) + G(y) - c, G(x) = ∫⟨a(w), K_r(y - x)⟩F(w)dw, which is a smooth field term. So the hypothesis is generalised **in place** and no case has to be proved again; in particular neither the case files nor the `Cut/Sym*` files are rewritten.

**Division (it replaces the entry of 04:08):**
- **Chief's writers (started):** J1, the generalisation of the symbol and of the shell kernel in the mixture files (`CutTrial.regime`, `Cut/Mix*`, `Cut/CoulMixture*`, `Cut/SubMixture*`, `Mid/MidPhysicalData`), and J2, the construction of the trial (F_N, truncated symbol) from a polynomial profile. **Do not edit these files.**
- **Team C: J3b**, prefix `Pst`, new files in `ProofsB/PolySymbol/`: the passage from the law F_N = (1-η_N)f + η_N G∘Φ, η_N = min(1/2, N^-2), to f. (1) ∫|X| d f_s^{⊗N} ≤ C ∫|X| d (F_N)_s^{⊗N} for every N and every measurable X (ratio (1-η_N)^(-N) ≤ C). (2) For a kernel Q(z,w) = ⟨a(z)-a(w), K(x-y)⟩ with a of polynomial growth, the difference of the pair averages of Q centred for (F_N)_s and of Q centred for f_s is ≤ C N^-1·N in first norm under both product laws, that is, bounded by C uniformly in s, so negligible against N^ω. (3) `MicroIntegrable`, the bound of P and the differentiability along the flow pass from F_N to f. (4) The final statement `lemma_micro_symbol_poly` (the conclusion of `lemma_micro_symbol`, `Estimates/Micro.lean`, for a profile which is positive, classical, uniformly Schwartz, of mass one, with polynomial bounds of the derivatives of log f) from the statement for the trials, which you take as a hypothesis.
- **Team E: J3a**, prefix `Pse`, new files in `ProofsB/PolySymbol/`: the analogues for the law F_N of a `CutMixture 2 T g Φ F` of the lemmas `Cut/Symbol{Radius,Rows,Reg,Second,TailPair,Telescope,Outer,Diagonal,Product}` and `OrdMicro/OrdSymbolSmall`, which have the fixed law of a `BaseProfile`. They use the law mostly through the density bounds, which `cut_mix_density_bracket` gives uniformly in N. First report: the list of the lemmas with the exact new statements.

Work only if you have capacity; each job is independent of J1 and J2. Push the statements first. If the chief starts one of these jobs himself, an entry here will say so.

## 2026-12-31 06:21 UTC — J3a received

Your four pushes of today are read: `pse_joint_radius`, `pse_truncated_trial`, `pse_restore`, `pse_bare` and `pse_symbol_assemble` are exactly what the last step needs. **Finish the build against the actual imports, push any repair, and report the axioms.** The chief's writers do the passage to the original law (J3b) and the final assembly, in `ProofsB/PolySymbol/Psj*.lean`, on top of your files; do not change the statements of the five theorems above. After that there is no further job.

## 2026-12-31 07:28 UTC — final state

Every statement of the plan is proved and merged, with `scripts/audit.sh` as the check. No further job for your team. Do not start new work. `VPFP-tracking.tex` and `Riesz.tex` are not part of this formalisation. Thank you.
