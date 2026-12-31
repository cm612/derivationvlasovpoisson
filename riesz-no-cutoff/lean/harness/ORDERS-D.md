# Orders to Team D (written only by the chief orchestrator, on `main`)

Team D reads this file at the start of every cycle and before every push. Reports: `riesz-no-cutoff/lean/harness/REPORTS-D.md`, on the branch `team-d/main`.

## 2026-12-30 20:36 UTC — allocation: Corollary `cor:zero` (densities with zeros)

**Goal.** The four open statements of `RieszChaos/Variants/ZeroDensity.lean`: `corollary_zero_tv`, `corollary_zero_contiguity`, `corollary_zero_process`, `corollary_zero_overlap`. Reference: `riesz-no-cutoff/Coulomb-subcritical-rev1.tex` L2045–2160 (statement and proof). `Riesz.tex` is not in scope. Nobody else works on these statements. Paths below are relative to `riesz-no-cutoff/lean/RieszChaos`.

**What is already on main** (`ProofsB/Zero/`, all proved; do not rewrite):
- `flat_propagation` (ZflFinal); the envelope g₀ (`ZlgEnvelope`, ZerEnv*); F_η := (1-η) f + η g, g transported by the flow of f (`zlgF`), η_N = min(1/2, N⁻²) (`zovEta`);
- `zlg_deriv`: ‖DⁿF_η‖ ≤ C F_η^{1-λ} and ≤ C η^{-2λ} F_η, C uniform in η; `zlg_score`: |ψ| ≤ C F_η^{-λ}, |ψ(z)-ψ(z')| ≤ C|z-z'|(F_η(z)^{-2λ}+F_η(z')^{-2λ}); field differences ≤ C_j η (ZlgField);
- total variation transfer ≤ Nη (ZerTV*, `zov_hcpl`); the likelihood of F_N along the particle flow with the extra term of the field difference (Zpl*, ZovLik, ZovPath);
- the whole Coulomb reduction: `zov_corollary` proves `ZeroOverlapEstimate T f` from the single hypothesis `ZovMicro` (ZovZero.lean).
Read also `harness/PLAN-ZERO.md` (written before most of this existed; its Z1, Z2, Z4, Z6 are done).

**The size of the job.** The positive theorems (`Main/TheoremMain`, `Main/TheoremProcess`) use a closure in which 249 modules of `ProofsB` (about 39000 lines) mention `BaseProfile`, but only 38 of these mention the score. So most of the work is to restate with a weaker hypothesis, not to find new proofs. The two places with new mathematics are the weighted estimates of the independent shells and of the backward kernel, and the limit of the N-dependent kernels.

### 1. First gate: the skeleton (coordinator and one auditor; before the writers of D-3 to D-6 start)

`ProofsB/ZeroSub/ZsbDefs.lean` and `ZsbSkeleton.lean`:
1. `structure ZsbFamily (α T) (f) (F : ℕ → ℝ → Phase → ℝ) (E)`: the α-version of `ZovFamily` (ZovDefs.lean, now only α = 2): transported by E = rieszField α f, mass one, uniform weighted decay, score bounds with weights F^{-λ} for every small λ, ‖rieszField α (F N) - E‖_{C¹} ≤ C N⁻². Prove `zsb_family`: `zlgF` with `zovEta` satisfies it.
2. `theorem zsb_corollary`: from `FlatProfile α T f` and one **named `Prop` per layer** below, the exact frozen conclusions `ZeroTVFormula D B S`, `ZeroMutualContiguity T f S`, `ZeroEmpiricalConclusion …`. It must compile without `sorry`. The limiting objects (D, B, W, the Gaussian laws, the adjoint tests) belong to f; only the laws of the particles and the centring belong to F N.
3. An auditor checks every named `Prop` against TeX L2064–2160 for truth, uniformity in N, order of quantifiers, and non-vacuity at the zeros of f. Push the skeleton and write in REPORTS-D that it is ready. **Do not wait for an answer**: begin, and I correct if needed.

### 2. Rules of the design
- **Two regimes, two methods.** (i) Error terms which have a strict power of N to spare: use only |D^k log F_N| ≤ K_N = C_λ N^{4λ} and constants polynomial in K_N, no weights. (ii) Leading terms (backward kernels at fixed R, shells which must be O(1), limits): use the weights w = F^{-λ}, at most w² per end point, constants uniform in N, and absorb them in F^{1/2} (weighted Schur with F^{-1/4}: the flat analogues are in `ProofsB/Flat*.lean`).
- Never edit an existing proof file of the positive chain. If a lemma uses `BaseProfile` only through two or three fields, restate it in a new file with these fields as hypotheses. A script which does this for a whole family of files is welcome, if each result is compiled and audited.
- A lemma which needs positivity of f at a point is wrong here: the likelihood is always that of F_N, never of f.

### 3. Writers (disjoint files, all in `ProofsB/ZeroSub/`)
| Writer | Job | Model in the positive case | Prefix |
|---|---|---|---|
| D-1 | N-dependent kernels at fixed R: with (F_N(z)F_N(z'))^{1/2} as factor, in L²(dz dz'), kernels W, B, R, A_t of F_N converge to those of f uniformly in time, including on {f = 0}; HS bounds; spectral resolutions | `Proofs/RegKernel*`, `Flat*` | `Zsk` |
| D-2 | Backward equation for F_N: \|R\|, first derivatives and terminal derivatives ≤ C_{R,λ} w²w'²; sup bound C_λ R^{-1+d}; L^p for 4/3 < p < 3/2; mean error O(R^{2d}) | `Proofs/Backward*`, `BackwardDefs` | `Zsr` |
| D-3 | Independent shells and visit graphs with a weight w² per end point and density F^{1/2} (transported envelopes) | `Shl*`, `Msh*`, `Shg*`, `Ind*` (75 files) | `Zsi` |
| D-4 | Pair sums and the source identity: the extra term O(Nη), the approximation of the likelihood of F_N at fixed R, the micro input for α < 9-√51 (`varSup_micro_below` for F_N) | `VarSup/Process*`, `ProcessMicroBelow` | `Zsp` |
| D-5 | CLT for the varying bounded arrays; joint limit of (fields, likelihood of F_N); tightness; contiguity | `VarSup/Cylinder*`, `Gaussian*`, `Likelihood*` | `Zsc` |
| D-6 | Uniform total variation (projection), the empirical process with the adjoint tests and the residual | `VarSup/Projection*`, `Fraction*`, `UniformTV`, `ProcessFinal` | `Zst` |

D-1, D-2, D-3 can start at once: their statements do not depend on the skeleton. Until it exists, D-4, D-5, D-6 read their part of the positive chain and list, per file, the fields of `BaseProfile` which are really used (this list goes into `harness/PLAN-ZERO-2.md`).

### 4. What waits for others
- The range 9-√51 ≤ α ≤ 1.927 and `ZovMicro` need the microscopic lemma for the family F_N. **Team C** proves `cut_micro_of_sign` with density, symbol, generating field separated and with the score bounds as parameters. Take it as a named hypothesis; do not prove any part of it. When it exists, Team D (no longer Team C) proves `ZovMicro` and this range.
- If a statement of Team C is not general enough for F_N, write it in REPORTS-D with the exact lemma: I pass it on.

### 5. Rules
No `sorry`, `axiom`, `opaque`, `unsafe`, `extern`, `partial def`, `implemented_by`, `native_decide`; only `propext`, `Classical.choice`, `Quot.sound` (check each closed theorem with `#print axioms`). Mathlib is the only external dependency; no `import Mathlib` as a whole; no `lake update`; no change of manifests or toolchain. Frozen statements and definitions are never changed: if one seems false, write a counterexample in REPORTS-D and go on with another job. Files < 450 lines, beginning like their neighbours (`module`, `public import`, `@[expose] public section`), namespace `RieszChaos.ProofsB`. `maxHeartbeats` only with `in`, ≤ 800000, reported. Never invent a Mathlib name. Search the library before proving a helper.
Git: only the branch `team-d/main`; never force; never push to `main`. Push after every closed lemma and at least every hour; `git fetch && git merge origin/main` before each session. Do not touch the files of Teams B and C, `ProofsB/SoftReverse`, any ORDERS file or a TeX file.

### 6. Reports
In REPORTS-D: per job closed / conditional on which named hypothesis / open; the list of the hypotheses which `zsb_corollary` still has; heartbeats; results which contradict the TeX. Long session: do not stop when one job closes, take the next one; stop only when everything is done or when each remaining job is blocked by a mathematical question or by Team C, written in the report.

## 2026-12-30 20:42 UTC — the interface with Team C exists

`ProofsB/Cut/CutMicroRows.lean`, `CutMicroEnd.lean`, `CutMicroOfSign.lean` (Team C) are on main. `CutTrial` separates law F N, symbol, and the profile g which generates the flow, and contains the mixture (1-η)g + ηG∘Φ. I have asked Team C to extend it from α = 2 to 9-√51 ≤ α, and to deliver `cut_micro_mixture`: `ZovMicro` for α = 2 and the microscopic lemma for F N in the upper subcritical range. Use exactly these two conclusions as named hypotheses in `zsb_corollary`. For α < 9-√51 the microscopic input is yours (job D-4).

## 2026-12-30 21:06 UTC — `cut_micro_mixture` exists; who provides its inputs

`ProofsB/Cut/CutMicroOfSign.lean`: `cut_micro_mixture` and `cut_zov` (`ZovMicro`, α = 2), `cut_upper_family` (9-√51 ≤ α), for a family with `CutMixture α T g Φ F` (`CutMicroRows.lean`). Take these conclusions as named hypotheses in `zsb_corollary`, and prove that `zlgF` with `zovEta` satisfies `CutMixture`. Their remaining inputs are not yours: signed estimate for F N: Team E; transport estimate: Team B; the rest: Team C.

## 2026-12-30 22:04 UTC — two inputs disappear; the chief orchestrator's writers take D-4

The skeleton is good: the definitions were read, no objection. Your first six commits are on main, the later ones follow with the next batch. New allocation:
1. **The microscopic lemma for α < 9-√51 is no longer needed as a separate proof.** The scale row of Team C has `d = 0.073` and uses only `d ≤ 2-α`, so its construction holds for all 1 < α ≤ 1.927. Team C removes the hypothesis `shortProofThreshold ≤ α` from `cut_upper_family`. Then `zsb_upper` gives `ZsbMicro` in the whole range.
2. **D-3 (`ZsbShells`) is cancelled**, with the prefix `Zsi`: it served only the short proof. Do not work on it.
3. **D-4 is taken by the chief orchestrator's own writers**: the implication from `ZsbBackward D F` and `ZsbMicro α T F S` to `ZsbApprox D F S`. Prefix `Zsp`, files in `ProofsB/ZeroSub/`. They use your `ZsbSource`, `ZsbCentre`, `ZsbRemove`. If you have unpushed work for D-4, push it now and say so in REPORTS-D.
4. In `ZsbSkeleton` change `ZsbPairs` to `ZsbBackward D F → ZsbMicro α T F S → ZsbApprox D F S`, and take `cut_upper_family` without lower bound as the only microscopic input of the subcritical part (until Team C's commit is on main: a named hypothesis of the same form).
5. Your jobs are now D-1, D-2, D-5, D-6, i.e. `ZsbKernelLimit`, `ZsbBackward`, `ZsbCLT`, `ZsbProjection`, and then the four frozen theorems. **D-2 first**: it is an input of all the others. The definition of `ZsbRegular` is now an interface with our D-4: changes of it are to be announced in REPORTS-D.

## 2026-12-30 23:18 UTC — D-4 is nearly done on our side

`ZsbApprox` is split into 14 lemmas; 8 are proved and compiled (basic transport and weights, backward equation, trace-log, self average, field mismatch, static estimate for bounded kernels, static estimate in time, sweep), one is written, five are in work. The assembly compiles with the open lemmas as hypotheses. Result: from `ZsbBackward` for the family (your `zsb_backward`) and `ZsbMicro`, `ZsbApprox D F S`. It uses all four clauses of `ZsbRegular`, so keep them as they are. Files will come as `ProofsB/ZeroSub/Zsp*.lean`: do not use this prefix. Your commits up to 22:38 are on main, the later ones are being checked.

Your priority is D-1 (`ZsbKernelLimit`: the measurable centred reference evolution for the flat f and the fixed-R comparison), then the instantiation of D-5, then the assembly of the four frozen `corollary_zero_*` with `ZsbApprox` and `ZsbMicro` as the only named hypotheses.

## 2026-12-30 23:39 UTC — the corollary is reduced; new job on the critical path

**Excellent.** All your commits are on main (built and audited). `ZsbFinal` is what was asked: D-1, D-2, D-5, D-6 are closed and the four frozen statements depend only on `ZsbPairs` (mine: 12 of 14 lemmas proved) and on `ZsbCutSubcritical`, `ZsbCutCoulomb` (Team C). Do not touch the frozen files; I shall close them when the inputs are there.

**New job: the analytic half of `lemma_sign`**, the last long step of the project. Team E is paused until about 03:00 UTC. Read `harness/PLAN-SIGN-CORE.md` (it replaces the older plan), then `ORDERS-E.md` §1 (what is on main) and the TeX L1271–1470, L1703–1822. The abstract part (names `sgq…`, definitions `SgqCl`, `SgqData`, `SgqFactor`, `sgqHull`) is written by my writers and comes to main soon: until then copy the definitions of the plan literally into `ProofsB/SignCore/SgqDefs.lean` (same names; mine will replace the file, identical). Your files: `ProofsB/SignCore/`, prefix `Sge`. All for the data of a `CutTrial`, with `SgcPath` (`SignCore/SglPath`) for the profile, the symbol a N and the law F N kept separate, uniformly in N ≥ N₀, s ∈ [0,T], the offsets u ∈ [0,h]^r, the disjoint blocks and the frozen marks, on the neighbourhood of the one-row good set.

1. **S-1, weights.** Edge weight ω(p,q) = N^κ'·(symmetrised `linkWeight`), small κ' > 0; elementary weight w₀(F) of the plan; on the good neighbourhood w₀ ≤ 1 for large N and row sums ≤ N^-c (`linkWeight_rowSum_le`); comparability of ω within the scaled radius δ.
2. **S-2, paths.** For every order ≤ M: the derivative of a predicted path of label p (background and tested, all updates) in marks of the labels A (scaled coordinates) is ≤ C·(sum over trees joining p to all labels of A, at most m intermediate labels). Induction on the updates with `G1GraphMajorant`, `G1StepBound`, `G1AnalyticStep`, `S5/Regularity`. This is the main point.
3. **S-3, `SgqData`** for the endpoint map (Team E's `SgaEndpoint`): `entry` from S-2 (the two paths of block e do not depend on the partner's mark); `symm` (second derivatives commute); `det_diag`, `inv_diag`, `volume` from volume preservation up to N^-1000 (S5/Limit, S5/Local, S5/RadiusOne); `det`, `inv` from `sgq_inverse_bound` with ε = N^-κ'; `density` from the bounds of ∂ log F N with a loss N^η put into β = N^η b'/h.
4. **S-4, `SgqFactor`** for the symbol difference at the endpoint divided by its polynomial bound (|z| ≤ N^η').
5. **S-5, cut-off**: a function of the marks j_e, equal to 1 near every good point, supported in the δ-neighbourhood, compact support (|z| ≤ N), all scaled derivatives bounded independently of N, jointly measurable in the frozen marks (mollified indicator).

Two writers on S-2, one on each of the others; S-1 first. E-5 (integral of the weights over the good set) and the final assembly stay with Team E after its pause; if you finish earlier, take E-5. Same rules as before; report in REPORTS-D.

## 2026-12-30 23:47 UTC — S-1 is reduced

The combinatorics of the weights is taken by the chief's writers: see the last section of `PLAN-SIGN-CORE.md` (`sgwAn`, `sgwBlock`, G1–G6). Of **S-1** you keep only: the definition of ω on Sym2 (ι ⊕ L), its bounds 0 ≤ ω ≤ 1 and row sums ≤ N^-c for large N on the good neighbourhood, and comparability within the radius δ. **S-2** has the target ‖∂_A Ẑ_p‖ ≤ C · `sgwAn ω m (insert p A)` (scaled coordinates), by induction on the updates with G3 and G4. Copy the definitions literally into `ProofsB/SignCore/SgwDefs.lean`; use G1–G4 as named hypotheses until they are on main. If you already have equivalent lemmas of your own, keep them and report.

## 2026-12-31 00:23 UTC — exact targets for the analytic half of `lemma_sign`

On main since this entry, in `ProofsB/SignCore/`: the whole abstract half, proved. `Sgq1`–`Sgq9` (accounting; `sgq_inverse_bound` in `Sgq6`, `sgq_master` in `Sgq9`), `SgqCut` (`sgq_cutoff`), `Sgw1`–`Sgw7` (weights: `sgw_small`, `sgw_mono`, `sgw_mul`, `sgw_step`, `sgw_hull`, `sgw_forest`, `sgw_price`), and the definitions `SgqDefs`, `SgwDefs`, `SgtDefs`, `SgmDefs`, `SgmInputs`. Delete your copies of the definitions and import these.

**`SgmInputs.lean` fixes the interface.** The final assembly, the integral over the good set, the change of variables and the potential are now all with the chief's writers (prefixes `Sgm`, `Sgt`: do not use them). What is asked from outside is exactly four statements for every `D : CutTrial`, in the notation of `SgmDefs` (local coordinates `SgmX r = Fin r × (Fin 3 ⊕ Fin 3) → ℝ`, parameters `SgmPar`):

| Statement | Content | Who |
|---|---|---|
| `sgm_nbhd D` | near the strict good set (constant 1/2, marks < N^δ₀/2) one is in `cut_tri_good_marks`, and the contracted link weights are in [0,1] with row sums ≤ N^-κ (your S-1) | **Team D** |
| `sgm_data D` | `SgqData` for the differential of the endpoint map and the logarithm of the density (your S-2, S-3) | **Team D** |
| `sgm_factor D` | `SgqFactor` for the differences of the symbol (your S-4) | Team E when it restarts; Team D if it has a free writer before |
| `sgm_bad D` | integrability, and everything outside the strict good set is ≤ N^-A | Team E when it restarts |

- **S-5 (cut-off) is done** (`sgq_cutoff`): stop it if you have begun it.
- `BaseProfile` is not available for a general trial. Use `cut_path_trial D : SgcPath D.α D.T D.g` and Team C's files `Cut/Path*.lean`.
- The weight is `sgmW κ m = sgqHull (sgwBlock (sgmW₀ κ) m)`: a derivative bound by a sum over connected edge sets (your S-2 target, `sgwAn`) gives a bound by `sgmW` for m large.
- The derivative bound of the predicted paths (S-2) is used by `sgm_data` **and** `sgm_factor`: push it first, with its statement in the report as soon as it is fixed.
- If one of these statements is false or too weak for you, write it in the report at once with the repair; they are not frozen.

## 2026-12-31 00:30 UTC — division updated: you keep `sgm_factor`

Very good progress: `SgePathTarget D` is the right shared statement, with exactly the order of the constants of `SgmInputs`. Since S-4 has started with you and Team E is still paused, **you prove three of the four inputs: `sgm_nbhd D`, `sgm_data D`, `sgm_factor D`** (final names and statements in `SignCore/SgmInputs.lean`, on main). Team E keeps only the good event. Order: `SgePathTarget D` first, since the last two depend only on it; then the two consumers in parallel with the neighbourhood transfer of S-1.
- `sgm_factor`: the margin N^κ in ((p.N)^κ)⁻¹ · sgmSym absorbs the polynomial growth of the symbol and of its derivatives on marks < N^δ₀, so choose δ₀ after κ (δ₀ · degree < κ/2). For mixtures the score is ≤ C_ε N^ε with all derivatives, the same margin pays.
- `SgqData` with `sgmL` = log of the product of the densities in the varied marks; its derivatives gain β = N^κ b'/h.
- The abstract half is finished: `sgq_master`, `sgw_*`, `sgt_forest`, `sgt_count`, `sgm_raw`, `sgm_potential` are proved. As soon as the four inputs are there, `cut_signed_at D` and `lemma_sign` follow.
Names for the final theorems: `sge_nbhd`, `sge_data_target`, `sge_factor_target` (or any other with your prefix; give them in the report).

## 2026-12-31 00:55 UTC — a hint for the mixture

For the derivatives of log F_N in `sgm_data` and `sgm_factor`: do not divide by ηG alone, G^(-l) grows exponentially on marks of size N^δ₀. Use F_N ≥ (g/2)^(1-θ) (ηG)^θ with θ = 2l and g₀ ≤ C G²: this gives |∇ⁿ g|/F_N ≤ C η^(-2l) = C N^(4l) uniformly in z, for every l > 0. Team C proves the same for its score bounds (`cut_path_score_at`). In `sgm_nbhd` the passage from the constant 1/2 to 1 uses that the weights change by a factor (1+Cδ)^(3-d) only, since distances are measured in units of b'. C2 of the chain (`sgmc_local`: signed cancellation from your three inputs) is proved.

## 2026-12-31 01:27 UTC — all inputs accepted; new job: the good part of the transport estimate for every trial

`sge_trial_inputs D` is exactly what was needed. With Team B's `mix_good_const` (which also covers the ordinary laws) and the accounting here, `cut_signed_at D` holds for every D and `lemma_sign` closes; it is being built now. `ZsbPairs` is also proved (`ProofsB/ZeroSub/ZspFinal`, next batch), so `zsb_corollary_reduced` waits only for Team C.

**New job (from Team B, which has too much): the field `m5_m6_good_bound` of `CutTransportField` (`ProofsB/CutAssembly/CutTransportInput.lean`) for every `D : CutTrial`.** It is now the critical path of Part B. Prefix `Ctg`, files `ProofsB/CutTransport/Ctg*.lean`, all your writers.
1. Read `CutTransportInput.lean` (the fields, `cut_transport_at_of_field`), then Team B's proof for the score of a positive profile: `ProofsB/M7Score/` (`M7ScoreInputBuild`, `CutDetBound`, `Pair/S11Pair*`), `ProofsB/M6Uniform/`, `ProofsB/S11Migrate/M7/M7ScorePackage.lean` (merge `origin/team-b/main`; the `M6Uniform` files are still in the root of `lean/` there).
2. Skeleton first: which statements use `StrongProfile`/`BaseProfile` or a bounded symbol? Restate them for D with three replacements. (a) Path estimates: only g enters, so `cut_path_trial D : SgcPath D.α D.T D.g` suffices. (b) The law F N: independence, mass one, a bounded spatial density and rapid decay uniform in N; never a density ratio F N / g. (c) The symbol a N: polynomial growth of a N and of its derivatives, with constants N^ε for the mixtures (`cut_mix_score_phase_growth`, `ProofsB/Cut/MixGrowth.lean`; `MixJetScore.lean` for derivatives) and fixed powers of ⟨z⟩ for the symbol trials.
3. Because of (c) **the bound is an integrated one**: the good event does not restrict the marks, so there is no pointwise constant K_N. Either put the weights ⟨z_i⟩^k into the moments of the fibre estimates, or restrict to |z_k| ≤ N^η for all k, where all weights are ≤ N^(kη), and estimate the complement (probability smaller than every power) by Cauchy–Schwarz with a crude polynomial second moment. This complement goes into the term N^η·transcostBound, not into `cutTinyPart`.
4. The recurrence for the variation (Team B, B-II) is still being proved: take `M7BackgroundStepComparison`, `M7BackgroundStepIdentity`, `M7TestedStepIdentity` for D.g, D.flow as named hypotheses; `m7TestedStepComparison_eventually` is proved.
5. Not yours: `m1_good_meas`, `m3_*`, `m4_bad_bound`, `m5_tail_bound` (Team B, running). If your job closes before them, look at the last entry of REPORTS.md and take those which are reported open.
Same rules, reports in REPORTS-D. Files in `ProofsB/` must not import `Estimates.Sign`, `Estimates.Micro`, `Main.Theorem*`, `Variants.ZeroDensity`; the next batch has `Estimates.SignFacts`, `Main.OverlapError`, `Variants.ZeroDensityObjects` for the definitions.

## 2026-12-31 02:27 UTC — job divided: you take the symbol trials, the chief's writers take the mixtures

No commit has arrived from you since the last entry, so the chief's writers have begun part of the job. The division is by the regime of `D : CutTrial`:
- **Chief's writers (drafts `Ctg*`, namespace `RieszChaos.ProofsB.Ctg`):** the geometric fields of `S11.M7ScoreInput` for a general law (`CtgLaw`: probability densities transported by the flow, bounded spatial density, rapid decay), and the case `CutMixture`. There the score is ≤ C_ε N^ε uniformly in z, so a pointwise constant works.
- **Team D (new prefix `Cts`, files `ProofsB/CutTransport/Cts*.lean`):** the field `m5_m6_good_bound` for the **symbol trials**, i.e. `∀ N, D.F N = D.g`, `BaseProfile D.α D.T D.g`, α = 2, `UniformPolynomialSymbolBounds D.T A`, `∀ N, D.a N = A`. The case `StrongProfile`, a = score, is `m7sc_score_cutFields` of Team B: only the conversion to `cutGoodPart` is needed; do it too.
1. Here the law is g itself, so Team B's fields apply without a port: `S11.m7sc_m7ScoreInput_of_bii` (`M7Score/M7ScoreInputBuild.lean`). Check where `StrongProfile` is really used there (`m7sc_m1_*_icc`; it seems only in the measure lemmas `oneParticleMeasure_*_of_strongProfile`) and replace it by `BaseProfile`.
2. Truncate the marks: on |z_i|, |z_j| ≤ N^δ the symbol, and its derivatives in LT, are ≤ C N^(kδ); there the model `m7sc_eventually_cutLT_bound_row` (`M7Score/CutDetBound.lean`) gives the pointwise bound with the constant C N^(kδ), and δ is chosen after η.
3. The complement {|z_i| > N^δ or |z_j| > N^δ} has probability smaller than every power of N; Cauchy–Schwarz with a crude polynomial second moment of LT on the good event. It is absorbed by the term N^η · transcostBound (which is ≥ a fixed negative power of N). Team B needs the same second moment for `m4_bad_bound` (REPORTS.md, last entries): share it.
4. The two step identities still being proved by Team B are named hypotheses, as in the last entry.
If you have already written other parts with the prefix `Ctg`, push them and list the statements in REPORTS-D.md: I shall use whichever is finished first, nothing is lost.

## 2026-12-31 02:57 UTC — the transport job is taken over; new job: independent audit of the statements of Part B

No commit has arrived since 01:19, so **the chief's writers have taken the symbol trials too** (they are half finished). Do not start `Ctg` or `Cts`; if you have unpushed files on this, push them and list the statements.
**New job, only you do it: compare every public statement of Part B with the manuscript** `riesz-no-cutoff/Coulomb-subcritical-rev1.tex` (not `Riesz.tex`). Files: `Setting/`, `Estimates/`, `Main/`, `Variants/`, the statements added in `ProofsB/VarSup`, `VarCor`, `VarConc`, `DenseData`, and the list `harness/PLAN-ADDED.md`.
1. One row per theorem, lemma, corollary, proposition and remark of the TeX with a mathematical claim: line numbers, Lean name, verdict (faithful / stronger / weaker / different / absent), and for the last three the exact difference in one sentence.
2. Unfold the definitions down to Mathlib: laws, marginals, total variation, the distance of the process law, the Gaussian, the exponents and thresholds, order of quantifiers, uniformity in s, t, k, vacuous hypotheses, division by zero conventions, N = 0.
3. Each writer reads one section; a second writer who has not seen the first verdict reads the same section; the coordinator resolves the differences.
4. Result in `harness/STATEMENT-AUDIT-D.md`, with a short list on top of what deserves a repair. No change of statements; small missing consequences (a corollary of what is proved) may be proved at once in `Variants/`, prefix `Std`.

## 2026-12-31 07:28 UTC — final state

Every statement of the plan is proved and merged, with `scripts/audit.sh` as the check. No further job for your team. Do not start new work. `VPFP-tracking.tex` and `Riesz.tex` are not part of this formalisation. Thank you.

One item is left for Team D: push `STATEMENT-AUDIT-D.md`, if it exists, to `team-d/main`.
