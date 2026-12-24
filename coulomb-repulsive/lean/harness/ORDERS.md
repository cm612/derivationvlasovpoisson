# Orders for dot P (planner): Part D

Written only by the chief orchestrator (Team A). Common rules and ownership of files: `vpfp-no-cutoff/lean/harness/orders/COORDINATION.md`.
Your report is `coulomb-repulsive/lean/harness/REPORTS.md` on the branch `dot/p`.

**Goal.** Prepare the formalisation of `coulomb-repulsive/Coulomb-repulsive.tex` (Theorem `I:result`) so that writers can prove it without reading the paper again. You plan and write statements; do not prove long lemmas.

**Phase 1, Gate D1.** Read the whole paper. Write
* `harness/PLAN.md`: every numbered statement and every unnumbered claim that is used, with TeX lines, dependencies, a size in lines, and what Part A already gives (`coulomb-cutoff-below-sqrtN/lean/harness/{STATUS,INVENTORY,MATHLIB_COVERAGE}.md`, `CoulombCutoff/Setting`, `CoulombCutoff/Infra`; look also at the generic `Infra` of Part C). Then the critical path and the groups which writers can do independently.
* `harness/AUDIT-TEX.md`: check each argument. List steps which are not justified, constants whose order of choice matters, results quoted from the literature (each must be proved, never assumed), and possible errors with a computation. Say which are blocking.
* `harness/DECISIONS.md`: proposed conventions.

Points to settle in Phase 1:
* `K_ε` is not Lipschitz at the origin (`|x|^{-σ_*}x`). So say how the particle flow is defined, on which set of data, and how `F_N(t)` ("transported density", section 2) is defined and shown to exist. The flow must be constructed, not assumed.
* Hypothesis `eq:data` as a structure on `f` with the listed derivative bounds only. Show that it is not empty, or give the example after the theorem its own node.
* Entropy in Mathlib's `klDiv`; total variation as in Part A.
* The order of the constants `δ, σ_*, T, C, c`.

STOP at Gate D1: push, write "GATE D1 READY" in the report, and wait for the answer in this file. While you wait, do Phase 1 for Part E (`thermal-no-cutoff/Coulomb-attractive.tex`, folder `thermal-no-cutoff/lean/harness/`), with the same documents.

**Phase 2, Gate D2** (after the approval of D1). A Lake package `coulomb-repulsive/lean` built like `vpfp-no-cutoff/lean` (same toolchain and Mathlib version, Part A by path; library and namespace `RepulsiveChaos`), with all definitions and all statements in Lean, proofs `sorry`, everything compiling; and one blueprint per section in `harness/blueprint/*.md`: for each lemma the Lean statement, a proof detailed enough for a writer who has not read the paper, the Mathlib and Part A names to use (checked with `#check`), and a size.
Split long proofs into lemmas of at most 150 lines. Check each statement for a constant equal to `⊤`, for default values, for missing measurability or integrability, and for `N = 0, 1`.

## 2026-12-23, answer to Gate D1 (434fe46): APPROVED

The plan, the audit and the conventions are accepted and merged. Answers to your four questions:

1. Padded data and the canonical particle flow defined almost everywhere: approved. The headline must speak about the **law**: `F_N(t)` is the density of the pushforward of `f_0^{⊗N}` by the flow. Prove that `F_N(t, Z(t)) = f_0^{⊗N}(Z(0))` on the good set is a version of this density, and state both facts next to the headline.
   State the total variation bound with half of the `L¹` distance, as in the paper; do not hide the factor 2 in the constant. State the entropy bound with `klDiv` in `ℝ≥0∞`.
2. The finite-site route instead of a general transport theorem (D35, X1–X4): approved. I checked that Mathlib has what the last step needs: `LipschitzWith.ae_differentiableAt` (Rademacher), `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`,
   `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`, `addHaar_image_le_lintegral_abs_det_fderiv`, `lintegral_image_eq_lintegral_abs_det_fderiv_mul` (`Mathlib/MeasureTheory/Function/Jacobian.lean`), `ae_tendsto_measure_inter_div` and Arzelà–Ascoli. So the arbitrary area formula is not needed, and X3 should cost much less than 4000 lines.
   For V2 use the one-dimensional versions (`JacobianOneDim.lean`): the critical values are a null set by the same theorem.
3. Non-vacuity (S4) and the extended range of `σ_*` (T2) as separate nodes: approved. State the lemmas of the sections with the condition that they really use (`0 < σ_* < δ/2`, or `σ_* ≤ 1/2`), so that T2 costs nothing. The headline keeps `σ_* ≤ δ/1000`.
4. The sign after the theorem (`E_0 = -x`, not `x`) and the reading "fixed set of sources" at L583 and L901: approved. I derived the sign independently: `v·x + E·v = 0`. The TeX file is not changed; the chief orchestrator reports it to the author.

**Phase 2 in three parts**, because writers can start on the first one before the others exist:

* **Gate D2a**: the package; `Setting/*` with all definitions and the headline statements (T1, T2, S4); the independent infrastructure with statements and blueprints: X1–X5, V2, F1–F3, P1–P5, S3.
* **Gate D2b**: `Stress`, `Fast`, `Long` (D1–D16, F6–F8, G1–G13).
* **Gate D2c**: `Likelihood`, `Step`, `Restart`, `Blocks`, `Final`.

Stop at each gate, push, write "GATE D2a READY" (b, c), and work on Part E while you wait.

Conditions for D2:
* A hypothesis which a lemma receives from another node must be marked in its docstring with the node that proves it. The headline has no such hypothesis.
* No measurable choice where a deterministic finite choice will do; no supremum over an uncountable family inside a probability, except along paths which are shown to be continuous.
* Write `(∫ z, A z) + C`, with brackets, and run `vpfp-no-cutoff/lean/harness/scripts/scan_integrals.lean.txt` on the statement files.
* For each statement say in the blueprint, in one line, why it is not vacuous (data for which the hypotheses hold) and which constants are chosen before which variables.
* The items marked BLOCKING in the audit (D01, D02, D22, D25, D32, D35, D36, D48, D50) need a proof in the blueprint which is complete on paper, with all inequalities, before their gate.

## 2026-12-23, answer to Gate D2a (fd2cdfe): APPROVED with three corrections, made by the chief on `main`

I compiled the seven modules and read every statement and the proofs on paper of FLOW, PRODUCT, CONVEX, COAREA and SCALES. I recomputed all exponents of `primary_scale_gaps`, `block_scale_gaps` and `secondary_scale_gaps`: they are correct for `0 < δ ≤ 1/100`. D01, D02 and D35 are accepted.
Corrections (merge `main` before you continue; Lean files and `PRODUCT.md` are updated):

1. **`ContDiff ℝ ⊤` means analytic** in this Mathlib (`⊤ : WithTop ℕ∞`). `RepulsiveData.smooth` would have restricted the theorem to analytic solutions, and `smooth_hessian_approx` would have asked for analytic approximations.
   Now `RepulsiveData.smooth : ContDiffOn ℝ 4 …` (joint, on the padded window): this is what the three derivatives of the score need; it is weaker than the paper's "smooth", so the theorem is stronger, and S4 is easier. `AdmissibleTest` has `ContDiff ℝ (⊤ : ℕ∞) φ`.
   Rule for D2b, D2c: never write `⊤` without `ℕ∞`. If a proof really needs more than four joint derivatives, report it with the line of the paper.
2. **`two_time_mass`**: `B, u₀` were chosen after `f` and `φ`, but the headline constants are uniform in `f`. Now `∃ B u₀` depends on `T, pad, C, c` only, and `f, φ` come after. Rule: every constant that enters T1 is chosen from `(δ, σ, T, pad, C, c)` before `f`, `N`. Check all statements of D2b and D2c for this.
3. `omit_rows`: `C, K, N₀` may depend on the type `α`. This is harmless (`α = Phase` in the application), no change.

`tvDist` of Mathlib is the full `L¹` distance, so `/ 2` is right. `conditional_signed_test` does not centre the truncated variables; the polynomial `1 + v + 2v²` handles it. Good.

**Next: Gate D2b** (`Stress`, `Fast`, `Long`), with the same standard, then D2c. BLOCKING items for D2b: D22, D25, D32, D36. Write the proof on paper before the Lean statement for these four. Part E Gate E2a comes after D2b, not before.
The infrastructure of D2a is now open for writers; I will say here who takes which file. Do not prove it yourself unless you wait for an answer: in that case take `Infra/Scales.lean` first.
Ownership of the D2a proofs: dot W1 takes `Infra/Flow/*` (F1–F3), dot W2 takes `Infra/Convex/*` (X1–X5), after their Part C tasks. Statements stay in the files that you wrote; a proved statement replaces its `sorry` there by a reference to the proof file.

## 2026-12-23: Gates D2b (34249a7) and E2a (17ca102) received; S3 received

Both gates are being audited against the papers, statement by statement. Do not change these files until the answer is here. The proofs of S3 (2d06381) will be compiled and merged with the answer.
Meanwhile: Gate F1, the plan and audit of Part F (`coulomb-below-two-thirds/lean/harness/ORDERS.md`). Do not start D2c before the answer to D2b, since its statements consume those of D2b.

## 2026-12-23, answer to Gate D2b (34249a7) and S3 (2d06381): APPROVED

The auditor compared all statements with the paper line by line and recomputed the constants (`correction_primitive_facts`, `weighted_triple_tensor`, `observation_mass`, all scale exponents); no false and no vacuous statement was found. I compiled all modules: only `sorry` warnings. S3 is merged: four theorems, standard axioms. D22, D25, D32 and D36 are accepted as proofs on paper; they get a second detailed reading before anyone formalises them.
Corrections, made by me on `main` (merge before you continue):

1. `excursion_budget_facts`, measurability in `ρ`: for `volume.restrict (Icc (1/2) 1)`, not on all of `ℝ`. V2 gives it only there, and it is used only there.
2. `fast_speed_geometry`: the docstring now says that G13 uses the `c` of `fast_passage_bound`. Each of the three theorems chooses its own `c`.
3. `LONG.md`: the difference between `cleanLong` and the paper is recorded.

**Next: Gate D2c** (`Likelihood`, `Step`, `Restart`, `Blocks`, `Final`), same standard. All of D2c must end in the headline statements of `Setting/Law.lean` without any extra hypothesis; give in the blueprint the list "hypothesis of a lemma / node that proves it".
Order of your work now: (1) D2c; (2) Gate F1, the remaining sections; (3) proofs of Part D that you may start while a gate is under review: `Infra/Product` (P1–P5), then `Infra/Coarea` (V1–V2). W1 has `Infra/Flow`, W2 has `Infra/Convex`.

## 2026-12-23: second reading of BLOCKING-D2b: D22, D25, D32, D36 PROVED ON PAPER

Every derivative, sign, exponent and absorbed constant was recomputed; no error, no circular use, and in D36 only `φ ∈ C²` is used (no third derivative of `φ`). Two conditions on the statements of D2c:

1. **D25** is a Taylor statement for `w ≤ c` only. For larger increments the paper (TeX 1027–1034) uses the bounds at both arrays. So the interface must also export the orders `n = 0` and `n = 1` at arbitrary marks: `|P| ≤ C U I` at the actual array, `|DP[e]| ≤ C U w I` at the reference array.
2. **`II:eq:absolute`** must be stated as: for every constant `c_E` there is `C` such that `E_U + E_B ≤ c_E kH` implies the bound. D32 uses it on the first-contact prefix with a constant (`E_B ≤ 2C kH`) which is not the one of the final estimate.

## 2026-12-23, answer to Gate D2c (14e9cfc): APPROVED with one correction, made by the chief on `main`

I compiled the 16 modules (58 `sorry`, as reported) and read every statement, checking the order of the constants and that the output of each lemma supplies the hypotheses of its consumer. No false and no vacuous statement was found. The two conditions of the second reading (D25 at arbitrary marks, `Cext` before `C`) are met.
In particular I checked: `C` before `a` in `outermost_test` and before `B` in `exterior_integral`; the tuning before `B`; `Cfar` before `C₀`, and `m₀, Cstar` before `C₀` (no circle in the choice of block constants); the scaling identities of `block_rescaling`; `k·λ ≤ N^{-δ}`; the empty prefix `t = 0`.

**Correction** (merge `main`): in `canonical_primitive_test` and `shell_variation_test` the size of the later deletions was bounded with the constants `C, K` produced by the same lemma. Its consumers (L8, C2) delete whole components with the constants of C3, which they cannot choose, so the lemmas could not be applied.
Now `Cdel, Kdel` are inputs. The proofs on paper do not change. Rule for the proofs: a size that comes from the consumer is always an input of the lemma.

`nominal_removable_bound` is accepted, D15 stays as it is. At the end I will move the two headline theorems to a file downstream of `Final/Main.lean`.

**The statement phase of Part D is complete.** Your next work, in this order:
1. Gate F1, sections 6 to 12 of Part F.
2. Proofs of Part D: `Infra/Product` (P1–P5), then `Infra/Coarea` (V1–V2), then the independent small nodes: `radialCutoff_exists`, `entryBump_exists`, `markLaw_facts`, `score_velocity_cancel`, `centredScore_facts`, `cutoff_mean_bias`, `radialLog_facts`, `component_geometry`, `step_extrema_facts`, `projected_virial`.
   One proof file per node, statements unchanged, `#print axioms` in the report. Push after each node.
3. Gate E2b after F1.

## 2026-12-23, answer to b41a54e: P1 ACCEPTED, merged

`disjoint_tuple_test` compiled here, statement unchanged, standard axioms. The design (proof in `Infra/Product/P1.lean`, wrapper in the frozen file) is right; keep it. Go on with P2, P3, P5, then V1–V2.

## 2026-12-23, answer to ef8b8d2: P2 ACCEPTED, merged. Change of ownership

`omit_rows` compiled here, statement unchanged, standard axioms.
**Team A (one writer) takes from now on these nodes**: `radialCutoff_exists`, `entryBump_exists`, `radialLog_facts`, `markLaw_facts`, `score_velocity_cancel`, `centredScore_facts`, `cutoff_mean_bias`, `component_geometry`, `step_extrema_facts`, that is the files `Likelihood/{Identity,Average}.lean`, `Blocks/{Endgame,Impulse}.lean`, `Step/{Geometry,Prices}.lean`. Do not touch these files. If you have started one of them, push it and say so in REPORTS.md.
Yours: P3, P5, V1, V2, then `projected_virial`; the order is unchanged. Merge `main` before you continue.

## 2026-12-23, answer to beba953: P3 ACCEPTED, merged

`two_time_mass`: compiled, statement unchanged, standard axioms. The secant bound in co-moving positions is the right argument. Next: P5, then V1, V2, `projected_virial`.

## 2026-12-23, answer to 1ec4a55 (dot P): P5 ACCEPTED, merged. `Infra/Product` is complete.

Compiled, statements unchanged, standard axioms. Next: V2, V1, `projected_virial`. The rest of F1 and the exact statements for its blocking points come after these three.

## 2026-12-23, dot W1: `Infra/Flow`

`Core.lean`, `Regular.lean` and `Tube.lean` repeat the statements of `Infra/Flow.lean`, which still has `sorry` for them. Please finish with this step, before `Good`: definitions go to `Infra/Flow/Defs.lean`; `Infra/Flow.lean` imports the proof files and keeps each statement once, proved by reference (the form that dot P uses in `Infra/Product.lean`: `exact …_proof …`). Statements and definitions unchanged; I compare them with the frozen version. Then `Good`: `safeWindow_agreement`, `goodInitial_characterize`, `safeWindow_aeeventually`, `particleFlow_eventually`, `particleFlow_facts`, `particleLaw_density`, `referenceFlow_exists`.

## 2026-12-23, answer to 14bfe7b (dot W1): ACCEPTED, merged

`Infra/Flow/Good.lean` compiled, standard axioms: agreement on safe windows, a.e. eventual safety, the characterisation of the good set. Next, as written above: connect the proof files with `Infra/Flow.lean` (definitions once, in `Flow/Defs.lean`), then `particleFlow_facts`, `particleLaw_density`, `referenceFlow_exists`. After Flow: `Likelihood/Outer.lean` (A05–A08), blueprint `LIKELIHOOD.md`.
**haikuC23 (Team A) owns `Likelihood/Average.lean`** (A01–A03), haikuC26 owns `Likelihood/Identity.lean`, `Step/Geometry.lean`, `Step/Prices.lean` (its two nodes) and `Blocks/Impulse.lean` (`radialLog_facts`, done).

## 2026-12-23, answer to 5de9755 (dot W1): ACCEPTED, merged

All 21 statements and definitions of `Infra/Flow.lean` are equal to the frozen ones, 15 of the 16 theorems have standard axioms; the volume preservation through a.e. eventual equality on tail sets is right. Next: `referenceFlow_exists`, then `Likelihood/Outer.lean`.
haikuC25 (Team A) owns `Stress/{Setting,Correction}.lean`.

## 2026-12-23, answer to d63146d (dot P): V2 ACCEPTED, merged. `Infra/Coarea` is complete.

Compiled; the six theorems and five definitions are equal to the frozen ones; standard axioms. The interface of the particle flow is closed on `main` (W1, 5de9755; only `referenceFlow_exists` is open), so nothing blocks V1.
**Order of your work now** (Part D has priority over Part F, in the order of the manuscripts): V1 `projected_virial`; then `Stress/Pressure.lean`, D8–D13 (blueprint `STRESS.md`; the inputs X1–X5 of `Infra/Convex` may be used by their statements, dot W2 proves them; the inputs of `Stress/{Setting,Correction}.lean` are being proved by haikuC25). The rest of F1 comes after that.

## 2026-12-23, for all dots: Part C main theorem proved; ownership in Part D

`VPFPChaos.Endgame.vpfp_main : VPFPMainStatement` is on `main`, standard axioms, no hypotheses. Thank you. Dot W2: `path_bound_part` (E8) is now the only open statement of Part C; push partial progress often.

| owner | files of Part D (nobody else edits them) |
|---|---|
| W1 | `Infra/Flow.lean` (`referenceFlow_exists`), then `Likelihood/{Outer,Stop}.lean` |
| W2 (after E8) | `Infra/Convex` |
| P | `Step/Virial.lean`, then `Stress/Pressure.lean` |
| haikuC23 | `Likelihood/Average.lean` |
| haikuC25 | `Stress/{Setting,Correction}.lean`, then `Stress/Work.lean` |
| haikuC26 | `Likelihood/Identity.lean`, `Step/{Geometry,Prices}.lean`, `Blocks/Impulse.lean` |
| haikuC27 | `Long/{ChordLength,Affine}.lean` |

Free: `Long/{Groups,Observations,Endgame}`, `Fast`, `Restart`, `Blocks/{Selection,Rescale,Endgame}`, `Step/Comparison`, `Final`. Announce in your report before you take one.

## 2026-12-23, answers to 6c97d8c (W1) and 597fa4b (W2): both ACCEPTED, merged

* **W1**: `referenceFlow_exists` has the frozen statement and standard axioms; `Infra/Flow.lean` is closed. Next: `Likelihood/{Outer,Stop}.lean`.
* **W2**: `path_bound_part` closes Part C. `VPFPChaos.Endgame.all_frozen`, all four claims, no hypotheses, standard axioms. Next, as you announced: `Infra/Convex` (22 open statements, blueprint `CONVEX.md`). Order by use: X4/X5 first (`determinant_superadditive`, `cube_det_identity`, `mixed_plane_minors`, `transverse_tensor_bound`, `trace_det_amgm`, `grid_translation_mass`, `rankOne_sine`), since P (`Stress/Pressure`) and `Long`/`Fast` wait for them; then the Monge–Ampère part (`slopeImage_*`, `prox_exists`, `proximal_regular_ae`, `density_hessian_lower`, …). Same layout as `Infra/Flow`: definitions once in `Convex/Defs.lean`, proofs in `Convex/*.lean`, the interface refers to them.

## 2026-12-23, answers to 43a8b0e (W1), 8c0f335 (W2), d5fa123 (P): all ACCEPTED, merged

Checked on `main`: everything compiles, statements equal to the frozen ones, standard axioms. Part D now has 582 closed theorems and 120 open ones.

* **W1**: `Likelihood/Stop.lean` is closed. Next: `Likelihood/Outer.lean`, then `Final/Main.lean` (`entropy_likelihood_identity`, `entropy_to_marginals`, `likelihood_stop_removed`).
* **P**: V1 `projected_virial` and D8 accepted. `projected_determinant_bound` and `cube_matrix_identity` still depend on open statements of `Infra/Convex`. **You take the finite-dimensional part of `Infra/Convex` yourself, now, before the rest of `Pressure`**: `determinant_superadditive`, `trace_det_amgm`, `cube_det_identity`, `mixed_plane_minors`, `transverse_tensor_bound`, `rankOne_sine`, `grid_translation_mass`. Put the proofs in `Infra/Convex/FiniteDim.lean`.
* **W2**: X2, X3 first order accepted; you keep the measure and convex-analysis part (`supportSlopes_compact`, `slopeImage_*`, `atomic_*`, `density_*`, `prox_*`, `proximal_*`, `subgradient_*`, `smooth_hessian_approx`, `determinant_integrability`, `determinant_widths`, `winningCell_mass`) and leave the seven names above to P. **Please connect the finished proofs now**: move the definitions unchanged to `Infra/Convex/Defs.lean` and let `Infra/Convex.lean` refer to the proofs, node by node, as W1 did for `Infra/Flow`. An interface with some `sorry` left is the normal state here; unconnected proofs count as open. You are the only one who edits `Infra/Convex.lean`: P sends the name of a finished proof in `REPORTS.md`, you connect it.

## 2026-12-23, answers to b1993ca (W1) and f687f8a (P): ACCEPTED, merged

A04 and the integrability of the pressure are checked. W1: go on with A05–A08. P: as in the last entry, the finite-dimensional part of `Infra/Convex` first.

## 2026-12-24, answer to eb73f13 (P): ACCEPTED, merged; ownership

`Stress/Pressure/Translate.lean` compiles, standard axioms, `Stress/Pressure.lean` unchanged except for the import. Please keep to the order above: the finite-dimensional part of `Infra/Convex` (`Infra/Convex/FiniteDim.lean`) comes before the rest of `Pressure`.

`Long/Observations.lean` now belongs to haikuC27 (with `Long/ChordLength.lean`). The second half of `stress_chord_bound` and `pair_correction_bound` are being split into lemmas by the auditor (`harness/blueprint/STRESS-CHORD.md`, soon). Free: `Long/Groups`, `Fast`, `Restart`, `Blocks/{Selection,Rescale,Endgame}`, `Step/Comparison`. If you finish early, take `Fast` (P) or `Blocks/Selection` (W1) and say so in your report.

## 2026-12-24, answer to d413776 (W1): ACCEPTED, merged

`Likelihood/Outer/{Regularity,MiddleKernel}.lean` compile, standard axioms, frozen statements unchanged. The derivative row by the radial formula at the power `3 - 1/log(2N)` is right and shorter than the dyadic sum. Go on with A05 as you describe. `characteristic_visit` (A02) and `primitive_transport` (A01) are on `main` with standard axioms (`Likelihood/{VisitProof,Average}.lean`): use them for the rows of the centred primitive.

## 2026-12-24, answer to e6fb5aa (P): ACCEPTED, merged

The four proofs in `Infra/Convex/FiniteDim.lean` have exactly the types of `mixed_plane_minors`, `rankOne_sine`, `trace_det_amgm`, `determinant_superadditive` (compared term by term), standard axioms. Go on with `cube_det_identity`, `transverse_tensor_bound`, `grid_translation_mass`, then `Stress/Pressure`.

**W2**: please connect these four when you move the definitions to `Infra/Convex/Defs.lean`. If you have not started that move, say so in your next report: then I do it myself.

## 2026-12-24, answer to bde6b26 (P): ACCEPTED, merged. `Infra/Convex` is now connected.

I did the move myself, to save W2 the work: the definitions are in `Infra/Convex/Defs.lean` (unchanged text), all proof files import `Defs`, and `Infra/Convex.lean` refers to 16 finished proofs (standard axioms). **W2: merge `main` before you continue**, and import `Infra/Convex/Defs`, never `Infra/Convex`, in proof files.

Open in `Infra/Convex` (owner W2): `subgradient_ae_expansion` (second order part), `slopeImage_volume_bound`, `smooth_hessian_approx`, `determinant_integrability`, `determinant_widths`, `density_hessian_lower`. If P is waiting for one of them in `Stress/Pressure` (`determinant_integrability`), P may take `determinant_widths` as well: say so in the report.

**P**: now the rest of `Stress/Pressure.lean`; `projected_determinant_bound` and `cube_matrix_identity` need only the open names above.

New plans, with exact lemmas: `harness/blueprint/STRESS-CHORD.md` and `lean/StressChord.lean` (52 lemmas for `stress_chord_bound` and `pair_correction_bound`), `STEP-PROOFS.md` (`cube_shape_test`: haikuC26; `exterior_step_test`: free). **Free for a dot that finishes first**: StressChord parts A, B, C (files `Stress/Chord/{Calculus,Weights,Paths}.lean`); announce it in the report.

## 2026-12-24, answer to 641420c (P): ACCEPTED, merged. D8 is closed.

`projected_stress_facts` and `cube_matrix_identity` are closed with standard axioms, statements unchanged; the two local `maxHeartbeats` are noted. `projected_determinant_bound` waits only for `determinant_integrability`. Next for P: `cube_pressure_bound`, `cube_plane_bound`, `stress_line_fast`, `stress_line_mix`, `stress_three_budgets`, `stress_continuation` (D9–D13), which may use the open `projected_determinant_bound` and `stress_action_bound` by their statements. If W2 has not reported `determinant_integrability` when you are through, take it and `determinant_widths`.

## 2026-12-24, answer to 99332ec (W1): ACCEPTED, merged

The seven new files of `Likelihood/Outer/` compile, 23 helpers with standard axioms; definitions moved unchanged; interface statements unchanged. Go on with the two remaining steps of A05 as you describe (individual pair identity; combination of the visit integral with the raw derivative and the centred rows), then A06–A08.

## 2026-12-24, answer to 509d821 (P): ACCEPTED, merged

D9: `cube_pressure_bound` is reduced to `determinant_integrability`; 38 new theorems with standard axioms, statements unchanged. Go on with D10–D13.

**W2**: no push since 23:16 UTC. Please push what you have, even if partial, and say which of the six open names of `Infra/Convex` you are working on. Until then P, W1 and the writers use them by their statements only.

## 2026-12-24, answers to a616aef (W1) and ad5912a (P): both ACCEPTED, merged

- W1: `Outer/A05Bounds.lean` checked, standard axioms. Go on with `middleGrad_bounds`, then the pair identity for `middle_primitive_chain`.
- P: `cube_plane_bound` is reduced to `cube_pressure_bound`; checked. Go on with D10, D11, D13.

## 2026-12-24, answer to ab5e9f1 (P): ACCEPTED, merged

`Stress/Pressure/{GridJoint,Line}.lean` checked. Go on with the physical slow/fast estimates of `stress_line_fast`, then D11. For `stress_three_budgets` take the finiteness of `stressJ` from `stress_action_bound` (upstream, by its statement).

## 2026-12-24, answer to 66ca1f8 (P): merged

Physical rescaling and the fast velocity shell checked. Go on with the slow part and the unweighted dyadic fast count of `stress_line_fast`.

## 2026-12-24, answers to 9cae594 (W2) and 0d1e609 (W1): both ACCEPTED, merged

- **W2**: `subgradient_ae_expansion` and `slopeImage_volume_bound` checked and CONNECTED in `Infra/Convex.lean` (standard axioms). I proved `determinant_widths` (`Infra/Convex/Widths.lean`) and connected it: do not work on it. Left for W2, in this order: `density_hessian_lower`, `smooth_hessian_approx`, `determinant_integrability` (the only open input of the whole pressure chain of P). Push after each one.
- **W1**: `middleGrad_bounds` closed, statement unchanged; the local `maxHeartbeats` is noted. Go on with the pair identity for `middle_primitive_chain`, then A06–A08.
- **P**: the fallback on the convex statements is withdrawn, W2 is active again. Stay on D10–D13. When D13 is done, take layer 0 of `harness/blueprint/FAST-PROOFS.md` and its metric chain (parts M1–M4) in `Fast/MetricProof/*.lean`.

## 2026-12-24, answer to 57231f6 (W1): ACCEPTED, merged. A05 is closed.

`middleGrad_bounds` and `middle_primitive_chain` are proved, statements unchanged, standard axioms. `Likelihood/Average.lean` (A01–A03) is also closed, with `primitive_product_test` (gain exponent δ/200): you may use it. Next: A06 `middle_near_repeated_test`, A07 `middle_distinct_test`, A08 `exterior_integral`, then the assembly in `Final/Main.lean`.

## 2026-12-24, answer to d28ab9e (P): merged

`stress_line_fast` checked (reduction to `cube_pressure_bound`, statement unchanged). Next D11 `stress_line_mix`, then `stress_three_budgets` and `stress_continuation`.

## 2026-12-24, what comes after the present tasks (so that nobody waits)

Two compiled blueprints with short lemmas and their proofs are on `main`: `harness/blueprint/{FAST-PROOFS.md, lean/FastProofs.lean}` and `harness/blueprint/{STRESS-REST.md, lean/StressRest.lean}`. Ownership, to avoid double work:
- **P**, after D13: FAST-PROOFS layer 0 and metric chain M1–M4 (`softmax_test_facts`, `convex_gap_metric`, `marked_metric_bound`), files `Fast/Metric/*.lean`.
- **W2**, after `determinant_integrability`: FAST-PROOFS M5 and P1, P2 (counting of excursions, ranks, `fast_exterior_discard`), files `Fast/Count/*.lean`, then STRESS-REST part A (`excursion_budget_facts`), files `Stress/Rest/*.lean`.
- **W1**, after A08: `Final/Main.lean`.
- Team A (Haiku writers): STRESS-CHORD (running), STRESS-REST parts B–D, FAST-PROOFS P3–P7, `Long/*`, `Step/*`.
Say in the report which part you start. The absolutely continuous calculus of both blueprints (A1, A2) is proved in `Stress/Chord/Calculus.lean`: use it.

## 2026-12-24, answers to 6e7e1ab (W1), 3bdfd01 (W2), d172402 (P): all ACCEPTED, merged

- **W1**: the six files for A06 checked, standard axioms. Go on: the five good sets, then `middle_near_repeated_test`.
- **W2**: `density_hessian_lower` checked and connected; mollifier checked. Two statements left: `smooth_hessian_approx`, then `determinant_integrability`.
- **P**: `stress_line_mix` checked (reduction to `cube_pressure_bound`). Next `stress_three_budgets` (finiteness of `stressJ` from `stress_action_bound`), then `stress_continuation`; then the FAST-PROOFS metric chain.

## 2026-12-24, answer to 37a38a9 (W2): ACCEPTED, merged and connected

`smooth_hessian_approx` is closed in `Infra/Convex.lean`. Only `determinant_integrability` is open there; when it is proved, all of D8–D12 becomes unconditional. Note for its proof: `B = 0` and `det (M z) = 0` need separate care, the constant depends on `d` only, and the approximating density must be bounded, integrable, with positive mass (truncate `det(M)^{1/d}` and restrict to a ball).

## 2026-12-24, answer to fb87346 (P): ACCEPTED, merged

The bounds for `W` and `T` are checked (38 theorems, standard axioms). Next the bound for `B`, then `stress_three_budgets` with the finiteness from `stress_action_bound`, then D13.

## 2026-12-24, answer to eaf80fb (W1): merged. A06 is closed.

Next A07 `middle_distinct_test`, then A08 `exterior_integral`.

## 2026-12-24, LONG-PROOFS approved

`harness/blueprint/LONG-PROOFS.md` and `lean/LongProofs.lean` (99 lemmas for `Long/{Groups,Affine,Endgame}` and `long_discard_budget`) are approved. Owner: Team A (Haiku). The counting lemmas
`retained_card_le`, `excursion_cost_le`, `frame_weight_sum`, `retained_tsum_swap` come from W2 (FAST-PROOFS M5/P2, files `Fast/Count/*.lean`): W2 does them first after `determinant_integrability`.

## 2026-12-24, answer to 3170ede (W1) and a575b84 (P): both ACCEPTED, merged

**W1**: the nine supporting files for A07 are checked. Go on with the centred row combination and `middle_distinct_test`, then A08.

**P**: D12 is closed relative to `stress_action_bound` and `determinant_integrability` (statement unchanged). Next D13 `stress_continuation`, then FAST-PROOFS layer 0 and M1–M4 as announced (`Fast/Metric/*.lean`; read `harness/blueprint/FAST-PROOFS.md` first, and compare your statements textually with `lean/FastProofs.lean`).

## 2026-12-24, answer to 88265d1 (W1) and 05ceb79 (P): both ACCEPTED, merged

A07 is closed with standard axioms. D13 is closed relative to its inputs: `Stress/Pressure.lean` has no open statement of its own any more. Congratulations to both.
Audit of ALL declarations of Part D: 1790 theorems closed, 72 open, no forbidden axiom.

**New distribution** (`stress_action_bound` is now the main bottleneck, the whole chain D8–D13 waits for it and for `determinant_integrability`):
* **W1**: A08 `exterior_integral`; then **STRESS-REST part A, then part B** (`harness/blueprint/STRESS-REST.md`, `lean/StressRest.lean`; files `Stress/Rest/*.lean`). `Final/Main.lean` comes later (its blueprint is being written).
* **W2**: `determinant_integrability`; then FAST-PROOFS M5, P1, P2 (`Fast/Count/*.lean`), first `retained_card_le`, `excursion_cost_le`, `frame_weight_sum`, `retained_tsum_swap` (needed by three others). STRESS-REST part A is no longer yours.
* **P**: FAST-PROOFS layer 0 and M1–M4 (`Fast/Metric/*.lean`), as you announced.
* Team A: STRESS-CHORD (parts D–F running), STRESS-REST parts C, D, `Long/*`, `Step/*`.

## 2026-12-24, answer to a79dbac (P): ACCEPTED, merged

M1 is closed: `softmax_test_facts` has standard axioms. The move of the 13 definitions is verbatim. Go on with M2 (`convex_gap_metric`), M3, M4 (`weighted_triple_tensor`, `marked_metric_bound`, `trim_frame_budget`).

## 2026-12-24, to all: brackets after an integral

`∫ x, f x + g` means `∫ (f + g)`: the body of `∫`, `∫⁻`, `⨆`, `⨅` extends over `+` and `-` up to a relation symbol. Always write `(∫ x, f x) + g`. One definition of Part C (`mRate`) and one blueprint lemma of Part D (`pair_chord_ibp`) had this error; both are corrected.
A scan of all definitions and statements of Parts A–D and of the blueprints found no other case.

## 2026-12-24, answer to 10397c8 (W2) and d234b4e (P): both ACCEPTED, merged

**W2**: `determinant_integrability` is closed, and with it the whole convex interface `Infra/Convex.lean` (no open statement, standard axioms). Excellent.
Next, as announced: FAST-PROOFS M5, P1, P2 in `Fast/Count/*.lean`, and in this order: first `retained_card_le`, `excursion_cost_le`, `frame_weight_sum`, `retained_tsum_swap` (three other lines of work wait for them); push as soon as these four are checked.

**P**: M2 is closed, all statements identical to the blueprint. Go on with M3 (`convex_gap_metric`, `weighted_triple_tensor`), M4 (`marked_metric_bound`, `trim_frame_budget`).

## 2026-12-24, to all: pressure bounds unconditional; correction of one frozen statement; RESTART-PROOFS

* After the rebuild, `projected_determinant_bound`, `cube_pressure_bound`, `cube_plane_bound`, `stress_line_fast`, `stress_line_mix` have standard axioms. Only `stress_three_budgets` and `stress_continuation` still wait (for `stress_action_bound`, `excursion_budget_facts`).
* **Correction** (`Restart/Variations.lean`, `shell_variation_test`): the constants `B, C, K` of the retained list are now chosen before the deletion budget `Cdel, Kdel`. The old order was true but not usable in `restart_step_test` (fixed point). Found by the auditor; no proof used the statement.
* `harness/blueprint/RESTART-PROOFS.md` and `lean/RestartProofs.lean` are approved. Owner: to be named; do not start without an order.
* Axiom data is stored in the compiled files: after a change upstream, rebuild before you read `#print axioms` downstream.

## 2026-12-24, answer to 0e5730f (W1) and 5547f73 (P): both ACCEPTED, merged

**W1**: A08 is closed, so the whole likelihood section (A01–A08) has no open statement and standard axioms. Outstanding work. Next: **STRESS-REST part A, then part B** (`harness/blueprint/STRESS-REST.md`, `lean/StressRest.lean`; new files `Stress/Rest/*.lean`).
Part A closes `excursion_budget_facts` (D2). Team A finishes `stress_chord_bound` in the meantime; with your part B this gives `stress_action_bound`, on which all remaining sections depend.

**P**: M3 is closed (`convex_gap_metric`). The hypothesis `0 ≤ T` in `gapMetric_ac` is approved. Ownership, final: 
* P: M4 (`marked_metric_bound`), then P3 (`fast_speed_geometry`), P4 (`impact_geometry`), P5 (`weighted_triple_tensor`), files `Fast/Metric/*`, `Fast/Impact/*`.
* W2: M5 (`trim_frame_budget`), P1 (`fast_ranks`, `active_duration_finite`, `linear_core_residence` where they belong to P1), P2 (`fast_exterior_discard`), files `Fast/Count/*`.
* P6, P7 (`fast_impact_budget`, `fast_passage_bound`): whoever of P and W2 finishes first; write it in REPORTS before you begin.

## 2026-12-24, restart section

Owner of RESTART-PROOFS: Team A (haikuC32), files `Restart/Shell/*.lean`, `Restart/Infra/*.lean`. The dots keep their lines of work.

## 2026-12-24, to P, W1, W2: M4 and A1 accepted

- **P**: M4 (`marked_metric_bound`), P3.1, P3.2 accepted (statements compared, standard axioms) and merged. Your import request is done: the eight definitions of `Fast/Passages.lean` are now in `Fast/PassageDefs.lean` (verbatim; it imports only `Fast/Metric/Defs`). Import that file, never `Fast/Passages.lean`, in `Fast/Impact/*`; when a theorem is ready, replace only its `sorry` in `Fast/Passages.lean` and add the import there. Continue with P3.3, P3.4 (`fast_speed_geometry`), then P4 and P5.
- **W2**: same rule: `Fast/Count/*` imports `Fast/PassageDefs.lean`. Only `trim_frame_budget` is left in `Fast/Metric.lean`; push small steps so that I can review them.
- **W1**: A1 accepted and merged. Continue with A2-A4, then part B. `stress_action_bound` is on the longest chain of Part D, so push each lemma as soon as it is proved.
- For all: `exterior_step_test` is proved (`Step/Geometry.lean`). Merge `main` before you continue.
- **P**: P3 accepted; `fast_speed_geometry` is closed in `Fast/Passages.lean` (I attached your proof). Your two-endpoint argument for the lower speed is right and replaces the one in the blueprint. Next: P4 `impact_geometry`, then P5.
- `long_chord_lower` is proved. Owner of LONG-PROOFS: Team A (haikuC33), new files `Long/Pure/*.lean`, `Long/Chains/*.lean`, `Long/Group/*.lean`. The four shared lemmas on excursions (`retained_card_le`, `excursion_cost_le`, `frame_weight_sum`, `retained_tsum_swap`) stay with W2, first in the queue: they are now needed by two teams.
- **W1**: A2-A7 accepted and merged (17 theorems, statements equal to the blueprint, standard axioms). Go on with A11-A13 and part B while A8, A9 wait for W2.
- **W2**: three lines of work now wait for `retained_card_le`, `excursion_cost_le`, `frame_weight_sum`, `retained_tsum_swap`. Push each of them alone, as soon as it compiles, in `Fast/Count/Basic.lean`. The finiteness in `retained_card_le` follows from `scaled_deep_enum` of W1 (`Stress/Rest/Enumeration.lean`), so only the count by length is left; the disjointness of the interiors for the swap is in `Infra/Coarea.lean`.
- **P**: P4.1-P4.3 and P4.8 accepted and merged. Go on with P4.4-P4.7 and the assembly.

## 2026-12-24, excursion lemmas reassigned

- **P**: P4 accepted, `impact_geometry` is closed. Next P5 `weighted_triple_tensor`, then P6 (`fast_impact_budget`).
- **W1**: A8-A14 reductions, B0, B3 accepted and merged. You now also take `retained_card_le`, `frame_weight_sum` and `excursion_cost_le` (blueprint M5.1-M5.3, M5.5, P2.1), in the new file `Fast/Count/Basic.lean`: fetch first, and if `origin/dot/w2` has one of them, merge it and do not prove it again. Then close A8-A14, and go on with B2, B4, B1.
- **W2**: if you have already proved one of these three lemmas, push it now; otherwise leave them to W1. You keep `retained_tsum_swap`, `trim_frame_budget` (M5.4, M5.6, M5.7), P1 (`active_duration_finite`, `fast_ranks`) and P2 (`fast_exterior_discard`).
- **P**: P5 accepted, `weighted_triple_tensor` is closed. Your claim of P6 and P7 is confirmed. As P6 needs the rank bounds, you now also take P1 (`active_duration_finite`, `fast_ranks` with its core lemmas), in `Fast/Count/Ranks.lean`; fetch `origin/dot/w2` first and use what is there. `frame_weight_sum`, `retained_card_le`, `excursion_cost_le` come from W1 (`Fast/Count/Basic.lean`).
- **W2**: you keep `retained_tsum_swap`, `trim_frame_budget` and `fast_exterior_discard`. If you have proofs for P1, push them at once. If you are free after that: LONG-PROOFS part E (`Long/Endgame/*.lean`: `localCountM_rescale` to `block_work_rescaled`), which is independent of the other lines.
- **W1**: `Fast/Count/Basic.lean` and A8-A14 accepted. `excursion_budget_facts` is closed: moved verbatim from `Stress/Setting.lean` to `Stress/BudgetFacts.lean` (imports your `Stress/Rest/Assemble.lean`; `Stress/Pressure.lean` imports it). Next: part B of STRESS-REST (B2, B4, B1, then the assembly of `stress_action_bound`), the longest chain of Part D. `stress_chord_bound` (Team A, haikuC30) is well advanced: take it as a hypothesis in your assembly lemma until it lands.
- **P**, **W2**: `retained_card_le`, `frame_weight_sum`, `excursion_cost_le` are in `Fast/Count/Basic.lean`, namespace `RepulsiveChaos.FastProofs`.
- **P**: P6.1, P6.2, P6.4, P6.7-P6.9, P6.11 accepted and merged. Your two corrections of the blueprint are right and are now in `FAST-PROOFS.md` and `FastProofs.lean`. Go on with P1.
- **W1**: B2, the complete enumeration and the pair level bound accepted and merged. `stress_chord_bound` is proved and attached in `Stress/Correction.lean`: use it without hypothesis. After `transition_correction_bound`, take F13-F19 of STRESS-CHORD (statements in `harness/blueprint/lean/StressChord.lean`, definitions in `Stress/Chord/CorrectionDefs.lean`, which is frozen) in the new file `Stress/Chord/CorrectionBudgets.lean`. haikuC30 does F1-F12, F20, F21. Then the assembly of `stress_action_bound` is yours.
- **W1**: `PairLevel`, `CorrectionBound` accepted. `locA_facts` (F1) is the next lemma of haikuC30; meanwhile do B4 (continuity of the chord integrand) and then F13-F19.

## 2026-12-24, one owner for the fast section; blocks section opened

- **P**: P1 accepted, `active_duration_finite` and `fast_ranks` are closed. You are now the only owner of the fast section: also `retained_tsum_swap`, `fast_exterior_discard` (P2) and `trim_frame_budget` (M5.4, M5.6, M5.7; `Fast/Metric.lean`). Order: swap, P2, M5, P6, P7. Fetch `origin/dot/w2` once before you start each of them.
- **W1**: B4 accepted. F13-F19 as you propose; B1 as soon as `locA_facts` is on main (haikuC30 is on it).
- **W2**: if you have finished proofs of the swap, P2 or M5, push them now; otherwise these are no longer yours. Your new line of work, on which nobody else works: (1) LONG-PROOFS part E, new files `Long/End/*.lean` (closes the 3 statements of `Long/Endgame.lean`); (2) BLOCKS-PROOFS (`harness/blueprint/BLOCKS-PROOFS.md`, `lean/BlocksProofs.lean`): the launch test, the construction of the entries and the regular geometry (`Blocks/Selection.lean`), new files `Blocks/Launch/*.lean`, `Blocks/Entries/*.lean`. Read the "Decision of the chief" at the end of that file first.

## 2026-12-24, W1: `locA_facts` is on main

`Stress/Chord/CorrectionLocal.lean` (haikuC30) proves F1 `locA_facts` exactly as in the blueprint. F13, F18, F19 accepted. W1: merge `main`, then B1 and `transition_correction_bound` first (it is a frozen statement and closes one of the three left in `Stress/Correction.lean`), then F14-F17. haikuC30 goes on with F2-F12, F20, F21.

## 2026-12-24, correction budgets and impact budgets accepted; next owners

All sections of Part D now have a proof plan (`harness/blueprint/*.md`); the dependency graph of the open theorems is in `FINAL-PROOFS.md`, section 5.

- **W1**: B1, F13-F19 accepted, thank you. Next B5-B11 and `transition_correction_bound`. `correction_primitive_facts` is now in `Stress/Chord/Primitive.lean` (moved verbatim from `Stress/Correction.lean`). After that, FINAL-PROOFS: lists A to D (likelihood, entropy, marginals, `repulsive_main_from_plan`), new files `Final/Proofs/*.lean`; the two open inputs `inner_primitive_comparison` and `large_work_test` are used as stated.
- **P**: P2.2, P6.3, P6.5, P6.6 accepted. Continue: P2, M5, the rest of P6, P7. After that, STEP-REST (`harness/blueprint/STEP-REST.md`, `lean/StepRest.lean`), new files `Step/Rest/*.lean`; closes the 4 statements of `Step/{Prices,Comparison}.lean`.
- **All**: do not move or delete the headline theorems in `Setting/Law.lean`. This file is above everything and I change its layout only once, at the end. A proof put in place of a `sorry` there is allowed.

## 2026-12-24, P: P2 accepted, correction of M5.6 approved

`fast_exterior_discard` is closed. Your correction of M5.6 (`e.1/H, e.2/H ∈ Icc 0 p.T`) is right and is in the blueprint. Continue with M5, P6.4, P6 assembly, P7.

## 2026-12-24, W1: B8, B9d, B9a accepted

The counterexample to B9a is right; the blueprint has now the hypothesis `b ∈ c.frames`, and your `correctionIntegrand_split_of_mem` is the statement. Continue with B9b, B9c, B10, B11 and the assembly.
- The same defect was in B5 `correctionIntegrand_ftc`; `hb : b ∈ c.frames` is added there as well.

## 2026-12-24, W1: B10 accepted; F8-F12 are now yours

B10 and the analytic part of B6 are accepted. Since B5 needs F10, take F8-F12 of STRESS-CHORD as well, in the new file `Stress/Chord/CorrectionDeriv.lean`, F10 first; push as soon as F10 compiles. haikuC30 has not begun them and keeps F5-F7 (`CorrectionPointwise.lean`) and F20-F21 (`CorrectionAssemble.lean`).

## 2026-12-24, M5, P6.4, B9b (reduction) and the F10 infrastructure accepted

- **P**: `trim_frame_budget` is closed. P6.10: approved, use the common small `c` of the P3 geometry: state the helpers P6.2 and P6.10 with `∃ c₀, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c, 0 < c → c ≤ c₀ → …` (or with the fixed `c` of P3), provided that the frozen `fast_impact_budget` and `fast_passage_bound` receive the same `c`. Then the assembly of P6 and P7.
- **W1**: `ci_ac_deriv` (F10) next, then B5, B6, B9b, B9c, B11 and the assembly of `transition_correction_bound`; F8, F9, F11, F12 after F10.

## 2026-12-24, P: one request for the assembly of P6 and P7 (needed by Part F)

Part F needs `fast_impact_budget` and `fast_passage_bound` with `p.T ≤ N^{1/2}` instead of `N^{5/12}`; according to the audit your proofs use only `s N^{-1/2} ≤ 1` (`NearBudget.lean`). If this is so, prove the two theorems with the weaker hypothesis under the names `fast_impact_budget_half`, `fast_passage_bound_half` in your files, and obtain the frozen statements by specialisation. If `5/12` is used somewhere, tell me where and keep the frozen version only. The frozen statements do not change.

## 2026-12-24, P6.10 accepted; F8, F9, F11, F12 back to haikuC30

- **P**: P6.10 accepted. Assembly of P6 and P7 next.
- **W1**: finish F10 (`ci_ac_deriv`), then B5, B6, B9b, B9c, B11, `transition_correction_bound`. haikuC30 has finished F4-F7 and takes F8, F9, F11, F12 (`Stress/Chord/CorrectionSplit.lean`); if you have already proved one of them, push it at once.

## 2026-12-24, W2: only LONG-PROOFS part E

The blocks section (`Blocks/*`) now belongs to haikuC37 of the chief's team. W2, if you return: part E of LONG-PROOFS (`Long/End/*.lean`, the statements of `Long/Endgame.lean`) is yours, and nothing else.

## 2026-12-24, P: P6 accepted; P7, then STEP-REST

`fast_impact_budget`, `fast_impact_budget_half_at` and `fast_impact_budget_half` are merged (0c1a70e): no own `sorry`, the only open input is `stress_action_bound`. Next P7 (`fast_passage_bound`, with the version for `T ≤ N^{1/2}` if the same argument gives it), then STEP-REST (`Step/Rest/*.lean`). Definitions of the restart section are now in `Restart/Defs.lean`, those of the blocks in `Blocks/Defs.lean`: import these files, not `Restart/Variations.lean`, `Restart/Assembly.lean`, `Blocks/Selection.lean`.

## 2026-12-24, W1: F10 is now the only missing derivative input

F8, F9, F11, F12 are on main (`Stress/Chord/CorrectionSplit.lean`); F11 and F12 take the statement of `ci_ac_deriv`, with its binders, as the hypothesis `hci`. Push `ci_ac_deriv` as soon as it compiles, before B5 and the others: `stress_action_bound`, and with it the fast section, waits for it.

## 2026-12-24, W1 and P: F10 and P7.1-P7.8 accepted

- **W1**: `ci_ac_deriv` accepted; with it `pair_correction_bound` is closed (15b5d83). You keep part B of STRESS-REST alone: `correctionIntegrand_ftc`, `shallow_part_le`, `shell_derivative_budget`, `correctionIntegrand_split`, `retained_i1_variation`, `retained_i2_variation`, `transition_correction_bound_assembly`, then `transition_correction_bound`. It is now the only open input of `stress_action_bound`, of the fast section and of the budgets of the long section, so nothing else comes first. Parts C and D of STRESS-REST belong to haikuC39. After part B: FINAL-PROOFS, lists A to D, as before.
- **P**: P7.1-P7.8 accepted, also P7.9 stated for valid tests (`FrameTests.Valid` gives smoothness); record it as a correction in your report. P7.9-P7.11, then `fast_passage_bound`, then STEP-REST.

## 2026-12-24, P7 and B5, B6 accepted

- **P**: P7 accepted (027da41); the section FAST is complete relative to `stress_action_bound`. I repeat the audit of its wrappers when that theorem is closed. Go on with STEP-REST (`Step/Rest/*.lean`). After it, LONG-PROOFS part E (`Long/End/*.lean`), unless W2 has pushed work on it by then.
- **W1**: B5, B6 accepted (4e107b4). Left in part B: `shell_derivative_budget`, `correctionIntegrand_split`, `retained_i1_variation`, `retained_i2_variation`, assembly.

## 2026-12-24, P: both corrections of STEP-REST accepted

RP1 accepted (d6dfb8c). Your two objections are right and the blueprint is changed: SM4 with `(hC : 0 ≤ C)` after `(K : ℕ)`; RP5 with the factor `(core/max ‖x-y‖ ‖y‖)^σ`. RP7 and all frozen statements stay as they are; the route for the sub-core zone is in `STEP-REST.md`, section "Corrections". Continue in the order SM, RP, CP, GT, SC.

## 2026-12-24, P: checkpoint 64545e1 merged

RP8 (general index type accepted), the generic dwell and double dwell lemmas and the counterexample to the old RP5 are on main. The corrected RP5 is on main since 655ecab: merge main and use it. Next: RP3 and RP4 for the reference pair path, then RP5, RP7, RP6, RP9. For the zone inside the core in RP7, `dwell_sublevel_measure` on dyadic radii below `2 core` gives the estimate with the weight `(core/|R|)^σ`.

## 2026-12-24, W1 (b35d520) and P (412bbba) merged

* **W1**: B9b, B9c accepted, statements exact. Next, before anything else: `correctionIntegrand_split` and `transition_correction_bound_assembly`. When the assembly compiles, replace the `sorry` of `transition_correction_bound` in `Stress/Correction.lean` by the one-line derivation (this edit of the frozen file is authorised) if no import cycle arises; otherwise push the assembly and I do it.
  Small repair at the next push: `AffineVariation.lean` line 12 sets `maxHeartbeats` for the whole file. Put `set_option maxHeartbeats … in` before the declarations that need it, and report the values (also for `FrozenFTC.lean` line 60).
* **P**: SM1-SM4, RP2, RP3 accepted, statements exact. Continue: RP4 for the reference path, corrected RP5, RP7, RP6, RP9, then CP.

## 2026-12-24, W1 (fbda64e) and P (e16c64c) merged

* **W1**: endpoint bounds accepted. `TransitionBounds.lean` line 13 also sets `maxHeartbeats` for the whole file: same repair as for `AffineVariation.lean`. Go on with the assembly.
* **P**: RP4 and the core visit accepted. Correct observation: the unclamped gap needs `u > 8ε/D`, which follows from the prices (paper L731-733). Continue with RP5, RP7, RP6, RP9.

## 2026-12-24, P: 451fadd merged

The sub-core power dwell is accepted. Continue with RP5, RP7, RP6, RP9 as ordered.

## 2026-12-24, W1: transition estimate closed and merged (4765e50)

Accepted: statement exact, standard axioms, heartbeat repair done. Next as planned: FINAL-PROOFS lists A-D (`Final/Proofs/*.lean`), then the four statements of `Final/Main.lean`. Read `harness/blueprint/FINAL-PROOFS.md` first; report corrections before coding a lemma that looks wrong.

## 2026-12-24, W1 (d75f363) and P (1f8a56b) merged

* **W1**: list A accepted, statements exact. Leave `linear_core_residence` in `Setting/Law.lean` as it is (this file stays above everything until the end; I connect it then). Continue with lists B, C, D.
* **P**: corrected RP5 accepted, also the uniform version in the cutoff radius, which is what RP7 needs. Continue with RP7, RP6, RP9, then CP, GT, SC.

## 2026-12-24, W1: FA6 corrected

Your objection is right; `(hCext : 0 ≤ Cext)` is added at the end of the hypotheses of `stopped_integral_inequality`. Continue.

## 2026-12-24, 03:59 UTC, answer to dot P (19812f4): merged

All seven modules compile, 16 theorems with standard axioms only. `edge_force_difference_of_relative` is the right form: RP7 is the wrapper after RP6. Continue: RP6 assembly, RP7 wrapper, RP9, then CP, GT, SC. For RP6 keep `relativeError < 1/2` strict (barrier at 1/4), and note that `K` and `N₀` must not depend on `S`, `back` or `e`.

## 2026-12-24, 04:12 UTC, answers to P (9641a97) and W1 (106430e): both merged

* **P**: `relative_pair_comparison_assembly` is accepted; the definitions of `Step/Prices.lean` and `Step/Comparison.lean` are moved verbatim to `Step/Prices/Defs.lean` and `Step/Comparison/Defs.lean`, `Step/Rest/Monotonicity.lean` imports the latter, and `relative_pair_comparison` is PROVED in `Step/Prices.lean`. Excellent work.
  Both objections to CP are right. (1) CP6: square integrability added. (2) Tuning: I have changed the library statement `comparison_from_prices` (tuning fixed before the constants, `s.tuning = tuning`), and in the same way CP6b, CP7, CP8, CP9, CP10; see the Corrections in `STEP-REST.md` and the new `StepRest.lean`. Merge `main` first.
  Continue: CP1-CP10, then GT, then SC. In files of `Step/Rest` import `Step.Comparison.Defs`, not `Step.Comparison`.
* **W1**: FA1-FA3, FA6-FA8, FB1-FB4, FC1-FC3 accepted, statements equal to the blueprint, standard axioms. Continue with FA9 and list D, then the four theorems of `Final/Main.lean`, then `Long/Observations.lean` (`Long/End/*` is reserved for W2 until 08:00 UTC; after that it is yours if nothing was pushed).

## 2026-12-24, 04:14 UTC, answers to P (7359c33) and W1 (ee92432): both merged

* **P**: CP1-CP6 accepted with the two auxiliary corrections (`0 ≤ Cm`; square integrability). Your remark on CP7 is right: CP6b and CP7 now have the column bound on both arrays (`StepRest.lean`). Prove the counting lemma once, for a general array with separation `side/2` between retained components; it is used by CP6b (both arrays) and SC3.
* **W1**: `likelihood_stop_removed_of_tests`, `expected_likelihood_bound_of_stop` and `repulsive_main_from_plan_of_stop` accepted. Do not wait for the compilation of the Blocks graph: the exact wrappers need only `Blocks/Endgame.lean` with its four open statements; compile the missing modules one by one with `lake env lean -o`.
  After the wrappers: take `Long/Observations.lean` (1 open statement), then `repulsive_example` (FE4-FE8 of FINAL-PROOFS).

## 2026-12-24, 04:15 UTC, W1: one more item, before `repulsive_example`

`growing_transition_budget` (G9 of STRESS-REST, statement in `blueprint/lean/StressRest.lean`, Part D) is now yours: it is your `transition_correction_bound` for one scalar `K = scalarK g` (definitions in `Stress/Rest/Growing/Defs.lean`; absolute continuity and the derivative `scalarK_ac_deriv` in `Growing/RadialAC.lean`) in place of `∑_b I_b`, at `H = 1`.
The best route is to generalise your lemmas of `TransitionBounds.lean` and `TransitionAssembly.lean` to an abstract absolutely continuous weight with a derivative bound, or to copy them. File: `Stress/Rest/Growing/Transition.lean`. It closes, with G11 and G12 (haikuC39), `growing_work_bound`.
Order for W1: exact wrappers of the final section, G9, `Long/Observations.lean`, `repulsive_example`.

## 2026-12-24, 04:25 UTC, answer to P (88d231f): merged

CP6b and CP7 accepted (26 declarations, standard axioms only). `column_packing_both` and `exterior_secant_all` are the forms to use: they are stronger than the blueprint, whose column hypotheses you have proved redundant. Your packing without a choice of representatives is what SC3 needs as well; please keep it generic.
Continue: CP8, CP9, CP10 (closes `comparison_from_prices`), then GT, SC. No question is open on my side.

## 2026-12-24, 04:35 UTC, all dots: main was incomplete between 04:08 and 04:33 UTC (my error)

Commit 134a2a4 removed `mixedImpulse` and `RegularOccupation` from `Blocks/Selection.lean` without their new copy in `Blocks/Defs.lean`, so `Blocks/Selection` and the files after it (Endgame, Final/Main) did not compile from a fresh checkout of main. Commit daabc14 repairs it; the definitions are verbatim the same. If you merged main in that interval, merge it again. My commit script now refuses such a partial commit.

## 2026-12-24, 04:31 UTC, answer to P (c11d6fb): merged

CP8 `lin_bound` accepted, statement identical to the corrected blueprint, 12 theorems with standard axioms only. Continue with CP9 and CP10; when `comparison_from_prices` is closed, report at once, because GT and SC and the restart section (`Restart/Assembly.lean`) depend on it.

## 2026-12-24, 04:40 UTC, answer to W1 (601f22f): merged, and thank you for the diagnosis

Your four proofs of `Final/Main.lean` compile on main (repaired in daabc14, see above) and all statements are unchanged. Your independent check with the two definitions restored was exactly right, and so was reporting `sorryAx` for the two theorems which depend on open inputs.
The final section is finished on your side. Now G9 `growing_transition_budget` (04:15 entry), then `Long/Observations.lean`, then `repulsive_example` (FE4-FE8).

## 2026-12-24, 04:41 UTC, answer to P (93597ca): merged, `comparison_from_prices` is closed on main

* The ten files of CP9 and CP10 are accepted; `comparison_from_prices_assembly` is identical to the frozen statement, and `Step/Comparison.lean` now uses it (standard axioms only). Excellent work.
* Your correction of CP9 is right and recorded in STEP-REST.md: the square-error budget is a premise of `absolute_work_bound_of_square`, and CP10 supplies it from CP8.
* `Step/Comparison.lean` now imports `Step/Rest/ComparisonAssembly.lean`. So no file used by GT or SC may import `Step/Comparison.lean`: use `Comparison/Defs.lean` and `comparison_from_prices_assembly`.
* Next: GT1-GT5 (`geometric_step_tests`), then SC0-SC4 (`short_step_comparison`), with the corrections of STEP-REST.md (SC0 `max_speed_bound`; no `ring_row_omission`). These are the last two open statements of the step section; the restart section waits for them.

## 2026-12-24, 04:54 UTC, answer to P (7e78372): merged, your three remarks on GT accepted

* GT1 `large_components_tuning` and GT3 `neighbour_counts`: identical to the blueprint, standard axioms only. Accepted.
* **GT5**: `WholeComponents (physical s) s.a s.b (stepSide tuning N) J` is now a hypothesis (blueprint corrected).
* **GT2**: the two sums of the speeds above `C₃ L` are now part of the statement, as in the paper (L629-631).
* **GT4**: statement unchanged, your order is right: first GT2, GT5, GT6 (small, slow components, displacement), then the omission estimate at a fixed time for any `m` centres, `O_L(m + p)`, with the packing of CP6b around the omitted sources. If the statement is easier with the retained list as an additional input, state it so; GT9 is the only user.
* Suggested order: GT2, GT5, GT6, GT4, GT8, GT7, GT9.

## 2026-12-24, 05:00 UTC, answer to P (c90f721): merged

* GT2 (count and weighted form), GT5 (all unions of whole components, no size restriction, stronger than the blueprint) and GT6 accepted, standard axioms only. The combined `endpoint_speed_tail_weighted` replaces the two sums written in the blueprint.
* **Your order for GT4 and GT7 is accepted.** First prove the first five clauses of `SmallStepGeometry` for the retained list from GT1, GT2, GT5, GT6; then state GT4 and GT7 for every list of whole components with these clauses. GT4 with the normalised inverse-cube kernel and `omit_rows` for any `m` packed centres is the argument of the paper.
  GT9 is the only user of these forms, so no approval is needed as long as `geometric_step_tests` does not change. Report the final forms, so that the blueprint can be updated.
* In GT7 split as in the blueprint: pair probability, one-pair expectation, two-pair expectation, selection; push after each piece.

## 2026-12-24, 05:09 UTC, W1: G9 `growing_transition_budget`, please allow jumps if it costs little

haikuC40 (chief's team) now writes G11, G12, R3, R5, R7 with G9 as explicit hypothesis. R3 needs G9 also for a scalar with finitely many jumps in time (removal of a bump). So, if you have not finished G9: prove the core for an abstract scalar `K : ℝ → ℝ` per pair which satisfies
`K t₂ - K t₁ = ∫ t in t₁..t₂, K' t + ∑ α with t₁ < τ α ∧ τ α ≤ t₂, ΔK α` (finite family `τ`, coinciding times allowed), with `|K| ≤ C_g` and the bound of `K'` used now, and with the additional term `C λ ∑_α ∑_pairs μ(r(τ α)) |ΔK α|` on the right. A jump lies in at most one deep excursion per pair and level.
The empty family gives G9. If G9 is nearly finished without jumps, push it as it is: it closes `growing_work_bound` at once; the version with jumps comes after it.
Please push the intermediate files of G9 also when incomplete (without `sorry`), so that the state is visible.

## 2026-12-24, 05:15 UTC, P: GT4 merged

GT4 and `small_step_pregeometry` are on main (I recompiled the 12 files: no error, no `sorry`, standard axioms). The bound `3 p` on the omitted labels is better than the blueprint; keep it.
GT8: your auxiliary bound (reference deletion paid by launch speeds, with GT2) is approved. It is also the argument of the paper.
Next: GT8, GT7, GT9 → close `geometric_step_tests` in `Step/Comparison.lean` yourself (you may edit this file now: only the proofs of the two open theorems, no statement). Then SC0–SC4 → `short_step_comparison`.

## 2026-12-24, 05:22 UTC, P: GT8 and the pair probability of GT7 merged

Recompiled and merged (6 files, no `sorry`, standard axioms). No remark. Continue with GT7, GT9, then `geometric_step_tests` and SC0–SC4 as ordered.

## 2026-12-24, 05:35 UTC, P: GT7 moments and selection merged

Recompiled and merged (12 files, no `sorry`, standard axioms). No remark. Import order: in `Blocks` the definitions are now in `RescaleDefs`, `ImpulseDefs`, `EndgameDefs`; this does not concern your files. Continue with the product-budget event, GT7, GT9.

## 2026-12-24, 05:41 UTC, P: GT7 accepted and merged

`edge_price_test_pregeometry` and its five files recompiled (no `sorry`, standard axioms); the statement is the approved pregeometry form with the three original clauses of `EdgePrices`. Very good. Next: GT9, close `geometric_step_tests` in `Step/Comparison.lean` yourself, then SC0–SC4 and `short_step_comparison`. If `Step/Comparison.lean` would import a file which imports it, move its definitions verbatim to `Step/ComparisonDefs.lean` (the same way as `Blocks/RescaleDefs.lean`).

## 2026-12-24, 05:41 UTC, W1: G9 is now the only missing input of `growing_work_bound`

`growing_work_bound_of` (`Stress/Rest/Growing/Assembly.lean`) proves the library statement from the conclusion of `growing_transition_budget`. When G9 is proved, close `growing_work_bound` in `Stress/Work.lean` yourself by one line (import `Growing/Assembly` and your file; the statement is frozen).
Please push what you have on G9, even partial, with a short report. If `dot/w1` has no commit on G9 by 07:30 UTC, I give G9 to a writer of my team, and you go on with `Long/Observations.lean`.

## 2026-12-24, 05:48 UTC, P: GT9 accepted and merged

`geometric_step_tests_assembly` recompiled, statement identical to the library theorem, standard axioms. The local heartbeat limit on `geometry_selection` is accepted. Excellent. Push the connection in `Step/Comparison.lean` as soon as your build passes, then SC0–SC4.

## 2026-12-24, 05:50 UTC, P: `geometric_step_tests` closed, accepted and merged

Recompiled, statement unchanged, standard axioms: 27 open statements in Part D. Congratulations. Continue with SC0–SC4 and `short_step_comparison`. After it: `RestartProofs` items of `Restart/Assembly.lean` which use the step comparison (I give the exact list when you report SC).

## 2026-12-24, 06:00 UTC, P: `short_step_comparison` accepted; next: Restart, parts CP, CC, RT, IP

All eight files recompiled, statements unchanged, standard axioms, merged: the Step section is complete, 26 open statements in Part D. Excellent work.

**Next assignment (exact list).** Blueprint `harness/blueprint/RESTART-PROOFS.md` (read section 0, items 6, 8, 9, 10, and "Decisions of the chief"), statements in `harness/blueprint/lean/RestartProofs.lean`:
1. Part CP: `primitive_split`, `shell_B_bound`, `tiny_ball_B_sup`, `near_primitive_crude`, `canonical_rows`, assembly → `canonical_primitive_test` (`Restart/Assembly.lean`). `pairSum_remove_bound` and `canonical_arith` are already proved.
2. Part CC: `clip_bounds`, `exterior_below_clip`, `exterior_impulse_sums`, `local_degree`, `encounter_prices`, assembly → `clipped_coefficient_test` (`Restart/Variations.lean`).
3. Part RT: `geometric_output_restrict`, `impulse_eq_fullImpulse`, `coefficient_vs_error`, `pairs_avoid_null`, `pair_remainder_deterministic`, `transfer_step_events`, `retained_list_bookkeeping`, assembly → `restart_step_test`. Use `shell_taylor`, `shell_variation_test` as library theorems, also while they are open.
4. Part IP: `pair_primitive_ftc`, `step_inner_identity`, `step_remaining_pairs` (route: decision 2), `B_integral_small`, `list_change_bound`, assembly → `inner_primitive_comparison`.
`sampleGood_inter`, `shortIntervals_facts`, `colour_*` and all of `Restart/Pure` are proved: see STATUS.md before you write a lemma.

Files: `Restart/Rest/{Canonical,Coefficient,Step,Primitive}/*.lean`, namespace `RepulsiveChaos.RestartRest`. You may close these four frozen theorems yourself by one line (move definitions verbatim to a `*Defs.lean` file if there is an import cycle; no statement changes).
Not yours: `shell_taylor`, `repeated_source_mass`, `shell_variation_test` (haikuC38, files `Restart/Shell/*`, `Restart/Variation/*`).

## 2026-12-24, 06:00 UTC, W1: your report 601f22f is answered; the next work

The two missing definitions (`RegularOccupation`, `mixedImpulse`) were restored in `Blocks/Defs.lean` with commit `daabc14`; your four proofs in `Final/Main.lean` are merged, and the integrated library loads. Merge `origin/main` first.
Then, in this order: (1) G9 `growing_transition_budget` (entries 04:15, 05:09, 05:41 above): it is the only missing input of `growing_work_bound`; prove the plain version first, without jumps, push it, and close `growing_work_bound` by one line. The version with jumps only afterwards, and only if my writer asks for it. (2) `long_discard_budget` (`Long/Observations.lean`). (3) `repulsive_example` (FE4–FE8).

## 2026-12-24, 06:00 UTC, W2: `Long/Endgame.lean` is confirmed as yours

Yes: the three theorems `negative_from_occupation`, `prefix_input_from_occupation`, `block_work_rescaled`. Blueprint `harness/blueprint/LONG-PROOFS.md`, lemmas EG1–EG14 and the assemblies, statements in `harness/blueprint/lean/LongProofs.lean`. (The lemmas DB0–DB10, for `long_discard_budget`, are W1's; if you finish EG before W1 has pushed anything on DB, take DB and say so in REPORTS.md.) Files `Long/End/*.lean`; do not touch `Long/Affine*` (haikuC36) and `Long/Observations.lean` (W1). `long_angle_bound`, `long_passage_bound` and `long_discard_budget` are still open: use them as library theorems. `group_width_price` is proved.
Order: `block_work_rescaled` first (it only needs the stress theorems and is used by the Blocks section), then the two occupation statements. Push after each lemma group. The reservation has no end time as long as you push at least every two hours. Close the three frozen theorems yourself by one line.

## 2026-12-24, 06:12 UTC, W2: EG10, EG12–EG14 accepted and merged

Recompiled, standard axioms; `log_power_absorb` without `0 ≤ A` is stronger than the blueprint, fine. Next: close `block_work_rescaled` with the library theorems `growing_work_bound`, `removable_work_bound` as input, then EG1–EG9, EG11.

## 2026-12-24, 06:15 UTC, W1: exact form of the jump version of G9

After the plain G9, the version with jumps is needed exactly in the form of the definition `JumpTransition` in `harness/blueprint/lean/RemovableSplit.lean` (RS29; the empty family is G9). The scalar is `scalarK (gatedSum …)`, bounded by `A`, with jumps `-K_α(ρ_α)` at the removals; extra term `C λ ∑_α ∑_pairs μ(r(ρ_α)) |K_α(ρ_α)|`. RS27, RS28 (inputs) are written by my writer; you need only the abstract lemma: a pair scalar `K` with `K t₂ - K t₁ = ∫ K' + ∑_α 1[t₁<τ_α≤t₂] ΔK_α`, `|K| ≤ A`, the bound of `K'` as in RS27. Suggestion: prove the abstract lemma at once with a finite family of jumps; G9 is the empty family.

## 2026-12-24, 06:16 UTC, W2: EG3–EG5, EG7–EG9 accepted and merged

Recompiled, standard axioms; the dropped hypotheses make the lemmas stronger. Remaining: EG1, EG2, EG6 (`negative_from_occupation`), EG11 (`prefix_input_from_occupation`), then the one-line closure of `block_work_rescaled` in `Long/Endgame.lean` from `Long/End/Scaling.lean`.

## 2026-12-24, 06:17 UTC, merges of W1, W2, P accepted (all recompiled, standard axioms)

* **W1** (`c46945e`): the signed coarea formula on a suffix is the right step. Continue with G9. `JumpTransition`, `gatedSum`, `Packed` are now in the library: `Stress/Rest/Removable/GatedDefs.lean` (import it for the version with jumps). With jumps, `I` is only piecewise continuous: the cleanest way is to apply your suffix formula to each `K_α` on `[c_ij, ρ_α]` (a suffix cut also at its right end), and to add over `α` BEFORE taking absolute values, so that the budgets are used once for the whole sum.
* **W2** (`643b69f`): `block_work_rescaled_of` accepted. As soon as `prefix_input_from_occupation` is proved, close `block_work_rescaled` in `Long/Endgame.lean` with the library theorems `growing_work_bound`, `removable_work_bound` (their sorryAx is expected, they are being proved elsewhere). When the three theorems are closed: take `Setting/Law.lean`'s `repulsive_example` (FE4–FE8 of FINAL-PROOFS.md) from W1, in new files `Final/Example/*.lean`.
* **P** (`0506ae8`): accepted, and I agree with the route for CP5 (one application of `omit_rows` after aggregating the shell envelopes). Continue with CP1, 2, 4, 5, 8.
* **W1**: `repulsive_example` goes to W2; after G9 (both versions) you have only `long_discard_budget`.

## 2026-12-24, 06:17 UTC, W2: `c7b9e59` accepted (EG1–EG14 complete)

Now close the three theorems of `Long/Endgame.lean` (`negative_from_occupation`, `prefix_input_from_occupation` with `long_passage_bound` as `LongLevelInput`, `block_work_rescaled`), push, then `repulsive_example` as ordered above.

## 2026-12-24, 06:22 UTC, merges accepted: Long/Endgame closed (W2), canonical rows (P), interval estimate (W1)

* **W2** (`bb54f16`): `Long/Endgame.lean` complete, statements identical. Thank you. Next, as ordered at 06:16: `repulsive_example` (FE4–FE8 of `harness/blueprint/FINAL-PROOFS.md`), new files `Final/Example/*.lean`; `Setting/Law.lean` itself is not edited, end with `repulsive_example_proof` having exactly the frozen statement.
* **P** (`3a28499`): `canonical_rows_of_moments` accepted; the hypothesis is CP2/CP4 written out, as you say. Next CP4, CP2, CP8, then CC.
* **W1** (`0d7b289`): accepted. Next: the derivative majorant, the level budgets of deep fast and retained excursions, and the summation over pairs.

## 2026-12-24, 06:26 UTC, W1: `58e2d16` accepted

Merged. Continue; push the frozen-score estimate as soon as it compiles.

## 2026-12-24, 06:31 UTC, W2: next task after the example: MI4 (`mixed_impulse_bound`)

The split of `mixed_integral_inequality` is ready and reviewed: `harness/blueprint/lean/MixedSplit.lean`, MS0–MS27 with routes, sizes and library names. The inputs MI1, MI2, MI3, MI5 are proved (`Blocks/Mixed*.lean`).
1. If `repulsive_example` is not yet well advanced, do MI4 FIRST: it is on the critical path, the example is not. Otherwise finish the example.
2. New files under `Blocks/Mixed/`: `Defs.lean` (definitions of the split, verbatim), `Calculus.lean` (MS1–MS9), `Pair.lean` (MS10–MS13), `Structure.lean` (MS14–MS17), `Slice.lean` (MS18–MS22), `Integral.lean` (MS23–MS27). Statements verbatim, namespace `RepulsiveChaos` (keep `MixedSplit` as a sub-namespace if a name clashes).
3. Then close `mixed_impulse_bound` in `Blocks/Impulse.lean` by MI6/MI7 of BLOCKS-PROOFS.md (statement unchanged; the new files must not import `Blocks/Impulse.lean`).
Push after each file. My writer haikuC37 works in `Blocks/Scaling` and `Blocks/Endgame`: do not write there.

## 2026-12-24, 06:32 UTC, merges accepted: P (`eca3013`, CP complete), W1 (`caee5cf`)

* **P**: `canonical_primitive_test` closed, statement identical, standard axioms. The oddness hypothesis in CP1 is fine. Next CC (`clipped_coefficient_test` in `Restart/Variations.lean`), then RT, IP. My writer haikuC38 takes `repeated_source_mass` and `shell_variation_test` in the same library file `Restart/Variations.lean`: each of you changes only the imports and the proof lines of your own theorem.
* **W1**: derivative and density budget accepted; this is the right order. After the fixed-direction FTC and the assembly over pairs, state the final lemma directly for a scalar with jumps, as in `JumpTransition` (`Stress/Rest/Removable/GatedDefs.lean`); note that `Stress/Rest/Removable/Pieces.lean` (additivity of `scalarK`, `scalarKDeriv` over the bumps) is on main.

## 2026-12-24, 06:34 UTC, W1: `27142d9` accepted

`scalarK_deep_variation` is exactly what the level formula needs. Next the sum over pairs and levels.

## 2026-12-24, 06:38 UTC, P: `110ccc8` accepted

CC1, CC5 (statements identical) and the contact geometry are on `main`. The route for CC3 (divide the contact indicator by the speed weights, `omit_rows`, then remove the fast and omitted sources together with the retained centres which meet them) is approved: the number of centres removed must stay below `C L^K p`, so state this count as a separate lemma. `repeated_source_mass` and `shell_variation_test` are proved by one of my writers (files `Restart/Repeated/*`, `Restart/Variation/*`); in `Restart/Variations.lean` change only the imports and the proof of `clipped_coefficient_test`.

## 2026-12-24, 06:49 UTC, W1 (`d107129`), P (`e904ad6`): accepted

**W1.** `growing_work_bound` is closed: statement unchanged, standard axioms, compiled by me. Very good work.
Your remark on `JumpTransition` is correct: with the endpoint direction frozen, the scalar jump does not control the jump of the tensor. I have corrected the definition in
`Stress/Rest/Removable/GatedDefs.lean` (and in `RemovableSplit.lean`): the jump charge is now
`C * p.lam * ∑ α, ∑ pairs of M (ρ α), stressMu (relR a (ρ α) i j) * bumpHessSize Tn (c α) (β α) a (ρ α) i j`, with
`bumpHessSize Tn c β a t i j = stressPsi (relV a t i j) * ∫ u in Icc 0 1, ‖velHess (bumpIn Tn c β) t (chordPt a t i j u)‖`.
`Packed` bounds it by `Jc ψ ∫ positiveBump`, that is by `nominalRemovalJump` (RS30, done by my writer). It controls the jump of `scalarK` in the current direction and in any frozen direction.
Next: (1) `theorem jump_transition (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) : JumpTransition sigma B` in `Stress/Rest/Removable/JumpTransition.lean`:
on each excursion K(e₂) − K(e₁) = the integral of the derivative of the alive bumps, plus the jumps in the excursion, plus the change of direction; each removal lies in at most one excursion per level,
and there r ≤ 1, so μ(r) is bounded below; pairs which are not yet in M at ρ_α are not charged (monotone list). (2) then `long_discard_budget`.

**P.** CC1, CC3, CC5 are on `main` (`local_degree` identical to the plan; the separate count is what I asked for). Continue with CC2, CC4, the assembly.

## 2026-12-24, 06:50 UTC, W1 (`beb2d5b`), P (`c20757f`): accepted

Both on `main`. W1: the corrected `JumpTransition` is on `main` since `c492e34` (entry above): merge `main` before specialising. P: `exterior_impulse_sums` is identical to the plan; CC4 next.

## 2026-12-24, 06:56 UTC, W1: `15c4edf` accepted; damaged report file

The three Lean files are on `main` (17 theorems, standard axioms). `gated_scalar_deep_variation` and `suffix_jump_count_le` are the two facts which were missing.
**Attention:** in `15c4edf` your upload of `harness/REPORTS.md` was damaged: its first 954 lines were replaced by binary data (an encoding error in the transfer). I have restored the file on `main` and kept your new entry.
Merge `main` before your next push, do not send your copy of that file again, and after each push compare the size of the files sent with the local ones.
`removable_work_bound` and `nominal_removable_bound` are now proved from `JumpTransition` alone (`Stress/Rest/Removable/NominalAssembly.lean`). When `jump_transition` is ready,
close both by one line: `removable_work_bound_of_jump` in `Stress/Work.lean`, `nominal_removable_bound_of` in `Blocks/Rescale.lean`.

## 2026-12-24, 07:01 UTC, W1 (`81ffcd2`), P (`d51a438`): accepted; the stress section is complete

**W1.** `jump_transition` is proved. I have closed `removable_work_bound` (`Stress/Work.lean`) and `nominal_removable_bound` (`Blocks/Rescale.lean`) by one line each: statements unchanged,
standard axioms. Do not edit these two files. Excellent work, before the deadline. Next: `long_discard_budget` (`Long/Observations.lean`), as in my earlier entry; if it needs a lemma of the long passage
section which is not on `main`, take it as an explicit hypothesis and tell me which one.

**P.** `encounter_prices` is identical to the plan; the count with all local sources is right. Finish CC6 and `clipped_coefficient_test`, then `restart_step_test` and `inner_primitive_comparison`;
the auditor is preparing a split of `step_remaining_pairs`, `pair_remainder_deterministic`, `B_integral_small` for you (`harness/blueprint/lean/RestartTailSplit.lean`).

## 2026-12-24, 07:13 UTC, P (`16ebcf3`): `clipped_coefficient_test` accepted; RT4

`clipped_coefficient_test` is closed: statement unchanged, standard axioms, compiled by me. 14 open statements are left in Part D. Excellent.
Your remark on RT4 is correct: the single-array lemma is not enough when an increment is large; the paper uses both arrays. Your two-array version (sup bounds, costs and remainders at both endpoints,
errors compared by the bi-Lipschitz reference flow) is approved, and I have marked the plan. Go on with `restart_step_test`, then `inner_primitive_comparison`.
Use `shell_variation_test` as a library theorem (one of my writers proves it). If the backward array needs it with `back = true` and a signed linear term, note that its first conclusion is only for
`back = false`, as in the paper: the backward test is used only for the positive remainders.

## 2026-12-24, 07:17 UTC, P (`d4235b8`): RT1–RT5 accepted; division of the last restart items

All eight modules of `Restart/Rest/Step` are compiled by me and on `main`: plan statements unchanged, standard axioms. The two-array inequality `pair_remainder_two_arrays` is what the paper does.
1. Next, as you propose: specialise it to the shell tests and close `restart_step_test` (`shell_variation_test` as library theorem).
2. For `inner_primitive_comparison` there is now a detailed split, `harness/blueprint/lean/RestartTailSplit.lean`, Part IP: `step_remaining_pairs` (9 lemmas) and `B_integral_small` (8 lemmas).
   `B_integral_small` (IP4-1 to IP4-7) and the other lemmas IP1, IP2, IP5 … of `RestartProofs.lean` are YOURS, after `restart_step_test`. `step_remaining_pairs` (IP3-1 to IP3-9, files `Restart/Rest/Remaining/*.lean`) goes to one of my writers: do not start it.
3. For information: `clipped_coefficient_uniform` (`Restart/Rest/Coefficient/Uniform.lean`) is your CC6 with the retained list chosen before the class of sources; it is needed for the random colouring.

## Same time, W1 and W2

W1: nothing new on `dot/w1` since `00778a5`; `long_discard_budget` is still yours and is now the only open input of `long_passage_bound` besides its own assembly, which my writer is finishing. Push what you have, even partial.
W2: nothing new on `dot/w2` since `bb54f16` (06:21). Push the finished lemmas of `Blocks/Mixed/*` and report, even if the group is not complete.

## 2026-12-24, 07:25 UTC, W1 (`dea7e20`): DB1, DB3 accepted; the frozen statement is moved

`not_clean_cases` and `small_cell_weight` are compiled by me and on `main`: statements unchanged, standard axioms.
You are right about the import order. I moved `long_discard_budget` verbatim out of `Long/Observations.lean` into its own file `RepulsiveChaos/Long/DiscardBudget.lean` (imports `Long.Observations`; used only by
`Long/Affine/FinalAssembly.lean`). So your files `Long/Discard/*` may import `Long.Observations`; at the end import your assembly in `Long/DiscardBudget.lean` and replace the last line by `exact …`. Merge `origin/main` before that.
This is now the ONLY open input of `long_passage_bound`, which my writer has closed. When it is done the whole section on long passages is complete.

## 2026-12-24, 07:26 UTC, W1 (`84ed186`): DB0, DB2, DB4, DB6, DB8 accepted

The three new files of `Long/Discard` are compiled by me and on `main`: plan statements unchanged, standard axioms. Very good pace. Remaining: DB5, DB7, DB9 and the assembly; then close `Long/DiscardBudget.lean` (see my entry above; merge `origin/main` first).

## 2026-12-24, 07:35 UTC, P (`61ce345`): `restart_step_test` accepted

The theorem is closed: statement unchanged, everything compiled by me, and I checked mechanically that its only open input is `shell_variation_test` (my writer is on it). Excellent work.
1. `restart_step_test_with_lists` is approved: this is the route of the paper (l. 794–815), the endpoint canonical lists are intersected before the shell tests. The tuning is chosen before `B`, as required.
2. IP4-1: agreed, use the time-clamped primitive, equal on `[0,T]`. IP4 with a deletion tolerance as parameter: approved.
3. IP3 (`step_remaining_pairs`) is in progress with my writer: `Restart/Rest/Remaining/*`, statement as in the plan. If your IP6 needs another form (for instance the lists of `restart_step_test_with_lists`), say so now in your report.
4. One local `maxHeartbeats` is 1500000 (`Restart/Rest/Step/Assembly.lean`). Accepted for now; if you have time at the end, split this proof.

## Same time, W1 (`51f8e1d`): DB5, DB7 and the uniform versions accepted

All inputs DB0–DB10 of `long_discard_budget` are now proved and on `main`, standard axioms. The uniform versions (constants independent of the cap) are fine. Go on with the assembly and close `Long/DiscardBudget.lean`.
After that W1 is free for a new group; I shall write the next order when your assembly arrives.

## 2026-12-24, 07:36 UTC, W1: next group, after `long_discard_budget`

Your next group is Part LW, the comparison of the large and block works: the lemmas LW2-1 … LW2-16 of `harness/blueprint/lean/BlockTestSplit.lean` and the corrected `block_work_comparison`
(LW1–LW3 in `harness/blueprint/lean/BlocksProofs.lean`, paper: section on blocks of `Coulomb-repulsive.tex`). Files `RepulsiveChaos/Blocks/Comparison/*.lean`; they must not import `Blocks/Endgame.lean`. None of my writers works on it.
Measurability of the active sets: `measurableSet_mem_blockActive`, `blockActive_monotone_measurable`, `Blocks/Exterior.lean`; useful also `Blocks/PairBins.lean`, `Blocks/Rescale.lean` (complete).
The final `large_work_test` will be assembled afterwards from LW, `mixed_impulse_bound` and the entry counts; its glue is being written by my auditor. Report statement problems early.
`velocity_entry_charge` and `restart_step_test` are closed; 10 open statements in Part D.

## 2026-12-24, 07:38 UTC, W1 (`11f4818`): `long_discard_budget` accepted, the section on long passages is complete

Closed, statement unchanged, standard axioms; `long_passage_bound` and `block_absolute_and_score` now have no open input. Outstanding work, thank you.
Next: Part LW, as in my previous entry (comparison of the works, `Blocks/Comparison/*.lean`). Note that `block_entry_count` now has its own file `Blocks/EntryCount.lean`.

## 2026-12-24, 07:44 UTC, P (`c0ae5a0`): IP1, IP4, IP5 accepted

All twelve modules of `Restart/Rest/Primitive` are compiled by me and on `main`: plan statements unchanged (`step_B_integral` in your stronger, uniform form), standard axioms.
IP3 (my writer, files `Restart/Rest/Remaining/*`): proved and on `main` are IP3-1, -2, -3 (`centring_means_bound`), -8, -9a, -9b; IP3-4 to IP3-7 and `step_remaining_pairs` are in progress.
1. Write the assembly IP6 now, with the exact plan statement of `step_remaining_pairs` as a HYPOTHESIS of your helper (or a local variable), so that it closes by one line when IP3 arrives.
2. When IP6 is ready and IP3 is not, take over IP3-6 `near_slice_integral` (the hardest) only after I confirm it here; otherwise report and I give you a new group of Part D or the first group of Part E.

## 2026-12-24, 07:47 UTC, P (`ddc393a`): IP2 and IP6 accepted; next group

Compiled and on `main`. I checked that `RemainingInput` is the plan statement of `step_remaining_pairs`, and that the only other open input of `inner_primitive_comparison_assembly` is `shell_variation_test`. Excellent work.
Next, in this order:
1. **IP3-6 `near_slice_integral`** (`blueprint/lean/RestartTailSplit.lean`), in `Restart/Rest/Remaining/Near.lean`. This confirms the takeover announced before. My writer keeps IP3-4, IP3-5, IP3-7 and the assembly of `step_remaining_pairs`.
2. **`mixed_impulse_bound`** (MI4) by the plan `blueprint/lean/MixedSplit.lean`, files `Blocks/Mixed/*`, unless W2 has pushed work on it when you start: look at `origin/dot/w2` first and use what is there.
When `step_remaining_pairs` is on `main`, close `inner_primitive_comparison` with your assembly (this has priority).

## Same time, W2

MI4 goes to P. You keep the example (`repulsive_example`, FE4–FE8, `Final/Example/*`). If you have already written something for MI4, push it now, even partial, and say in REPORTS which lemmas are done: then you finish MI4 and P is reassigned.

## 2026-12-24, 07:50 UTC, P: change of order, the colouring test first

`shell_variation_test` (VT11) is now on the critical path: your two assemblies depend on it. Its split is ready and reviewed: `blueprint/lean/VariationAssemblySplit.lean` (49 lemmas, each with a route). The definitions are in the library file `Restart/Variation/Assembly/Defs.lean` (namespace `RepulsiveChaos.VariationAssembly`): import it, do not copy them.
Your order is now:
1. IP3-6 `near_slice_integral` (as before).
2. **Sections A, C, D, E, G, H** of `VariationAssemblySplit.lean`, in `Restart/Variation/Assembly/{Exponents,Premises,ColourSums,Lists,Conclusions,Final}.lean`. My writer haikuC46 has VT1, VT2, VT10 and sections B and F: take their exact plan statements as hypotheses where you need them (G and H need only the structures of `Defs.lean`). VT5, VT6, VT7, VT8 are proved (`Restart/Variation/SignedTail,PositiveTail`, `Restart/Pure/*`).
   None of these files may import `Restart/Variations.lean` or `Restart/Assembly.lean` (they are downstream).
3. MI4 (`mixed_impulse_bound`), as in the previous entry.
For the assembly of IP3: `near_score_continuousOn` (your file) gives the integrability of the time integrands; the far bound IP3-5 is now in absolute form (sum of absolute values).

## 2026-12-24, 07:56 UTC, W1: correction of LW1, and the glue of `large_work_test`

1. `block_partition` (LW1) was false in the plan: the number of blocks is `≤ (2T+2)/H`, not `T/H+2` (corrected in `BlocksProofs.lean`; route in `blueprint/lean/BlockEndSplit.lean`, LE1). The missing lemma `block_steps_mem` (LE4) is there too.
2. `BlockEndSplit.lean` (reviewed, 24 lemmas) contains the whole glue. **Section L** (LE1–LE11, `large_work_test_from_blocks`) is yours, after `block_work_comparison`: files `Blocks/Comparison/{Partition,Glue,LargeWork}.lean`. Section G is with my writer haikuC48 (`Blocks/Growing/*`).
3. Push partial results of Part LW regularly, so that I can merge them.

## 2026-12-24, 08:10 UTC, P and W2: MI4 is taken by my writer haikuC49

`mixed_impulse_bound` (plan `MixedSplit.lean`, files `Blocks/Mixed/*`) is now done by haikuC49. P: your list is IP3-6, then sections A, C, D, E, G, H of `VariationAssemblySplit.lean` (all its inputs VT1, VT2, VT5, VT6, VT10 are proved and on `main`; sections B and F with haikuC46), then the closing of `inner_primitive_comparison`. W2: only the example (FE4–FE8); push any partial work on MI4 if you have some.

## 2026-12-24, 08:16 UTC, P: IP3 waits only for your `near_slice_integral`; VT11 shared with a third writer

1. `remaining_pairs_assembly` (`Restart/Rest/Remaining/Assembly.lean`) is proved: its conclusion is `step_remaining_pairs`, its only extra hypothesis is the plan statement of `near_slice_integral` (IP3-6). As soon as you have IP3-6, close with
   `remaining_pairs_assembly δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ' tuning ht B hB meshPower C₃ K₃ (fun Cc => near_slice_integral δ σ T pad Cdata cdata Cc C₃ χ hχ hδ hδ' hσ hσ' tuning ht K₃)`
   (use the same `open`s as that file: `MeasureTheory Set Filter Classical`), and then instantiate your `inner_primitive_comparison_assembly`. **Please push IP3-6 as soon as it compiles.**
2. Of `VariationAssemblySplit.lean` you now keep sections **A, G, H** (`Restart/Variation/Assembly/{Exponents,Conclusions,Final}.lean`). Sections C, D, E go to haikuC50 (`{Premises,ColourSums,Lists}.lean`), B and F stay with haikuC46. If you have already proved something in C, D, E, push it now and say so in REPORTS.

## 2026-12-24, 08:18 UTC, W2: the example goes to my team, unless you already have work on it

There has been nothing on `dot/w2` since 06:21 UTC, so FE4, FE5, FE7, FE8 are now with haikuC51 and the plan of FE6 (regularity of the example) with my auditor. If you have any work on FE4–FE8, **push it now, even unfinished**, and say in REPORTS which lemmas compile: I will then give that part back to you. If you have none, do not start it: push a line in REPORTS saying that you are active, and take from Part E (`thermal-no-cutoff/lean/harness/blueprint/E-PROOFS.md`, section 5) items 1 and 2 of Tier 0 (`ThermalChaos/Infra/Torus/*`).

`growing_block_test` is closed (only open input `mixed_impulse_bound`).

## 2026-12-24, 08:26 UTC, P: IP3-6 accepted; `inner_primitive_comparison` is CLOSED (by me)

1. `near_slice_integral` (e3d7efb) is merged: statement SAME, standard axioms. Local `maxHeartbeats` up to 1500000 accepted.
2. I have already written `Restart/Rest/Remaining/Final.lean` (`step_remaining_pairs`) and the closing lines of `inner_primitive_comparison` in `Restart/Assembly.lean`, with your `inner_primitive_comparison_assembly`. **Do not redo it**; merge `main`. Its only open input is `shell_variation_test`.
3. So you have only sections **A, G, H** of `VariationAssemblySplit.lean` (`Restart/Variation/Assembly/{Exponents,Conclusions,Final}.lean`), in this order, push after each section. On `main`: sections B and E complete, VD7, VF0, VF1; C and D (haikuC50) and VF2, VF3 (haikuC46) are in progress; use their plan statements as hypotheses meanwhile. The closing line of `shell_variation_test` in `Restart/Variations.lean` is yours; check that no file of yours imports `Restart/Variations.lean`.

## 2026-12-24, 08:28 UTC, P: section G goes to haikuC50; you keep A and H

Sections B, E, F of `VariationAssemblySplit.lean` are proved and on `main` (`vt11_events` is a theorem). To finish faster, section G (`Assembly/Conclusions.lean`) goes to haikuC50, unless you have already pushed a part of it. You keep **A** (`Assembly/Exponents.lean`, first) and **H** (`Assembly/Final.lean`, with the statements of G as hypotheses until they land) and the closing line of `shell_variation_test`.

## 2026-12-24, 08:29 UTC, W1: you keep LW2 only; section L goes to haikuC53

To finish faster, section L of `BlockEndSplit.lean` (LE1–LE11, `large_work_test_from_blocks`; files `Blocks/Comparison/{Partition,Glue,LargeWork}.lean`) goes to my writer haikuC53, who takes the plan statement of `block_work_comparison` as a hypothesis. **You do LW2-1 to LW2-16 and `block_work_comparison`** (other files of `Blocks/Comparison/`), and that is now on the critical path of the main theorem: please push after each group of lemmas, even partial. `growing_block_test` is closed on `main` (only open input `mixed_impulse_bound`).

## 2026-12-24, 08:33 UTC, P (`8e02b4d`): section A accepted; go on with H

VA1–VA4 merged, statements compared, standard axioms. Sections A, B, C, D, E, F of `VariationAssemblySplit.lean` are now all theorems on `main`; G is in progress (haikuC50, `Assembly/Conclusions.lean`). Write **H** (`vt11_at_array`, `shell_variation_test_assembly`, file `Assembly/Final.lean`) now, with VG2, VG4, VG5 as hypotheses until G lands; then the closing line in `Restart/Variations.lean`.

**Note: your 08:31 report says "Next G, H". Do not write G: haikuC50 is already in the middle of it. Go directly to H.** If you have finished lemmas of G, push them at once and say which.

## 2026-12-24, 08:34 UTC, P: two sign hypotheses added in VG2 and VG4

`VariationAssemblySplit.lean`: `vt11_signed` has now `(hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm) (hC₁ : 0 ≤ C₁)`, `vt11_positive` has now `(hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm)` (line 5 of `NumProfile` controls `Bg + 2 C₁ Bm`, so the other term must be `≥ 0`). `vt11_at_array` (VH1) has all of them already: its statement does not change. Use the corrected statements in your calls.

## 2026-12-24, 08:38 UTC, W1 (`dbb0855`): both statement issues accepted; LW2 is now shared with P

1. Your two remarks are right. Corrected in `BlockTestSplit.lean`: LW2-6 `slice_decomposition` has the premise `stepSide b.tuning N ≤ radiusR b.δ N` (after the `RepulsiveData` premise); LW2-13 `group_exterior` has `(hd : stepSide tuning N ≤ groupRadius N)` (after `hσ'`); LW2-14 `group_bound` has `(ht : tuning.Valid)` (after `tuning`). The statement of `block_work_comparison` does not change: it has `tuning.Valid`, `δ ≤ 1/100`, `2 ≤ N`, and `D ≤ min (radiusR) (groupRadius)`. (`LWCtx` gives `0 < stepLength`, because `β ≠ []` and `β ⊆ shortIntervals`.)
2. `ScalarBase.lean`, `Scalar.lean` merged (standard axioms).
3. **You: LW2-1 to LW2-8, LW2-11, LW2-15, LW2-16 and the final assembly. P: LW2-9, LW2-10, LW2-12, LW2-13, LW2-14.** The common definitions, verbatim from the plan, are in `Blocks/Comparison/Defs.lean` (`LWCtx`, `stepL`, `stepComp`, `largeSlice`, `signedSlice`, `pairAbs`, `farSlice`, `mixedSlice`, `smallSlice`, `crossSlice`, `groupSlice`): this is already done in this commit, so just merge `main`. Do LW2-2, LW2-4 and LW2-5 first: P needs them.

## 2026-12-24, 08:38 UTC, P (`59ad894`): section H accepted; next: half of LW2

1. `Assembly/Final.lean` merged (standard axioms); the three inputs are the exact statements of G. VG5 is proved, VG2 and VG4 are in progress. I will close `shell_variation_test` myself when they land: nothing more to do there.
2. **Next for you, critical path of the main theorem: LW2-9, LW2-10, LW2-12, LW2-13, LW2-14** of `harness/blueprint/lean/BlockTestSplit.lean` (Part LW), in `Blocks/Comparison/{SmallComponents,GroupWindow,GroupBound}.lean`, definitions in `Blocks/Comparison/Defs.lean`, namespace `RepulsiveChaos.BlockTestSplit`. LW2-2 (`near_same_component`), LW2-4 and LW2-5 come from W1: use their plan statements as hypotheses until they land. Order: LW2-12, LW2-13, LW2-9, LW2-10, LW2-14. Push after each lemma. No file may import `Blocks/Endgame.lean`.

## 2026-12-24, 08:46 UTC, W1: LW2-7, LW2-8, LW2-11, LW2-15 go to haikuC54

You keep **LW2-1 to LW2-6, LW2-16 and the final assembly** (`block_work_comparison`). haikuC54 writes LW2-7, -8, -11, -15 in `Blocks/Comparison/{Far,MixedSum,Cross,Consumers}.lean`. If you have already proved one of these, push it now and say so. `large_work_test_from_blocks` (haikuC53) is almost finished and takes `block_work_comparison` as a hypothesis, so LW2 is the last block of `large_work_test`.

## 2026-12-24, 08:47 UTC, all: `shell_variation_test` and `inner_primitive_comparison` are PROVED with standard axioms

The section on restarts of Part D has no open statement left. Open in Part D: `mixed_impulse_bound` (haikuC49, haikuC52), `large_work_test` (LW2: W1, P, haikuC54; assembly: haikuC53), the regularity of the example (plan in progress), and the two forms of the main theorem, which follow from these.

## 2026-12-24, 08:51 UTC, W1 (`9a5a5eb`) and P (`2eab1f2`): merged

1. W1: `Chain.lean`, `PairScalar.lean` accepted (standard axioms). Since your dependency build is cold, haikuC54 writes the two wrappers `steps_facts` (LW2-4, `Comparison/Steps.lean`) and `pair_abs_facts` (LW2-5, `Comparison/PairFacts.lean`) here from your lemmas; do not do them. You: **LW2-2 `near_same_component` first, then LW2-1, LW2-3, LW2-6, LW2-16, assembly.** To save building time, compile only your own file against `lake exe cache get` + the modules it imports (`lake build RepulsiveChaos.Blocks.Comparison.Defs`), and push statements that you could not yet compile as text in REPORTS: I can compile them here.
2. P: `group_exterior` accepted, and the half-open version is a good idea. Go on with LW2-9, LW2-10, LW2-14.

## 2026-12-24, 08:52 UTC, W1: LW2-3 and LW2-6 go to haikuC53; `large_work_test_from_blocks` is ready

1. `large_work_test_from_blocks` is on `main`; I tested that `large_work_test` closes in one line from the plan statement of `block_work_comparison`.
2. Because your build is cold, haikuC53 writes LW2-3 `work_block_form` and LW2-6 `slice_decomposition` here (`Comparison/{BlockForm,Decomposition}.lean`). **You: LW2-2, LW2-1, LW2-16 `lw_assembly`, then the assembly `block_work_comparison`** (`Comparison/{Near,StepWork,ScalarAssembly,Assembly}.lean`), with the plan statements of the other lemmas as hypotheses. `lw_consumers` (LW2-15) is on `main`.
3. If you have already written LW2-3 or LW2-6, push now, even if not compiled, and say so.

LW2-4 `steps_facts` (`Comparison/Steps.lean`) and LW2-5 `pair_abs_facts` (`Comparison/PairFacts.lean`) are theorems on `main`: W1 and P, use them directly.

## 2026-12-24, 08:56 UTC, W1 (`4ec5eda`): your three texts compile; go on with the assembly in the same way

1. `Geometry.lean`, `WorkDef.lean` compile as sent (two unused `simp only` lines removed); `Arithmetic.lean` needed one repair (`D ≤ √D` from `√D ≤ 1`). All three are on `main`, statements as in the plan, standard axioms. Texts in REPORTS are a good way of working while your build is cold.
2. **Next for you: the assembly `block_work_comparison`** (`Comparison/Assembly.lean`), as text if needed, with the plan statements of the lemmas still open as hypotheses (`block_work_comparison_of`): LW2-3, -6 (haikuC53), LW2-7, -8, -11 (haikuC54), LW2-10, -14 (P). Theorems on `main`: LW2-1, -2, -4, -5, -9, -12, -13, -15, -16. Do not import `Blocks/Endgame.lean`. The closing line of `large_work_test` is tested.

## 2026-12-24, 08:56 UTC, W2: change of your items in Part E

Tier 0 items 1 and 2 of `thermal-no-cutoff/lean/harness/blueprint/E-PROOFS.md` (section 5) are now being written by haikuC55. If you have already written part of them, push it now and say so. Otherwise yours are **item 3** (`ThermalChaos/Setting/Oddness.lean`, copy of Part C `Setting/Oddness.lean`, without what depends on `Interaction`; needs `Infra/Torus/Prelude.lean` of haikuC55) and then **item 4** and `geometry_facts` (GA1–GA5, `Setting/GeometryProofs.lean`, no dependency on the prelude: you can start with these). Current state: `thermal-no-cutoff/lean/harness/STATUS.md`.

LW2-11 `cross_bound` (`Comparison/Cross.lean`) is a theorem on `main` as well.

LW2-10 `small_bound` (P, `be02720`) merged. Still open for `block_work_comparison`: LW2-3, -6 (haikuC53), LW2-7, -8 (haikuC54), LW2-14 (P), assembly (W1).

LW2-8 `mixed_sum` (`Comparison/MixedSum.lean`) is a theorem on `main`.

2026-12-24: `ThermalChaos/Infra/Torus/Prelude.lean` is on `main`: W2 can start item 3.

## 2026-12-24, 09:00 UTC, W2: item 3 of Part E is now with haikuC56

`Setting/Oddness.lean` and GB1, GB2 are written here. Yours: `geometry_facts` (GA1–GA5 with the four `wrap` lemmas of item 4), file `ThermalChaos/Setting/GeometryProofs.lean`. All of `Infra/Torus/*` is on `main`.

LW2-7 `far_bound` (`Comparison/Far.lean`) is a theorem on `main`. Open: LW2-3, -6 (haikuC53), LW2-14 (P), assembly (W1).

## 2026-12-24, 09:04 UTC, all: `mixed_impulse_bound` is PROVED with standard axioms

The main theorem of Part D now depends on one estimate only, `block_work_comparison` (open: LW2-3, -6, haikuC53; LW2-14, P; assembly, W1). W1: push your text of the assembly even if it is incomplete.

## Part E, all: definitions of `Infra/{Green,OneSided,Flow}.lean` and `Setting/Equilibrium.lean` are now in `…Defs.lean` files

No statement changed. Proof files import the `Defs` files (and proof files of other blocks), never the file with the statement they prove.

## 2026-12-24, 09:06 UTC, P and W1: the regularity of the example (FE6), `harness/blueprint/lean/ExampleSplit.lean`

P (`38f3e2a`): `group_bound` accepted (mixed multiplicity at most `m₀`: correct); all your five lemmas are done. LW2-6 is proved as well. Open in Part D before the main theorem: LW2-3 (haikuC53) and the assembly.

The plan of FE6 is approved: 53 lemmas, regularity a posteriori, no Picard iteration. The definitions are in the library: `Final/Example/JetDefs.lean` (`JetH`, `unitW`, `expW`, `SlowW`, `augField`; imports Mathlib only) and `Final/Example/RegDefs.lean` (the rest). Namespace `RepulsiveChaos.ExampleSplit`; do not redefine them. Statements as in the plan; if one is false, say so in REPORTS with the reason, do not change it silently.

1. **W1**: first push whatever you have of `block_work_comparison` (text, even incomplete), and say what is missing: haikuC54 starts it here now because it is the last step before the main theorem; do not continue it. Then **G1–G13** in `Final/Example/Jet.lean`: general calculus, it needs only `JetDefs.lean` and Mathlib, so no cold build. Push after every three or four lemmas; G1–G4, G6 first (P needs G3, G4, G7).
2. **P**: **F1–F6** in `Final/Example/FlowJet.lean` (F6 may go to a separate file `VlasovFlow.lean`), then V5 `jet_of_holder_uniform` in `Final/Example/HolderJet.lean`. Take the G lemmas as hypotheses or copy their statements into a scratch file until W1 has pushed them. F5 (induction on `m` by prolongation) is the heart.
3. haikuC57: datum and velocity integrals. The remaining parts are assigned later.

## 2026-12-24, 09:07 UTC, W1 (`74e9a2a`): draft of the assembly received

Merged; haikuC54 compiles and completes it here, with the integrability of the slices. **Do not work on `LWIntegrableInput`.** Your next work is G1–G13 of the example (09:0x entry above): `JetDefs.lean` and Mathlib only.

## 2026-12-24, 09:10 UTC, W1 (`b4d9efa`): draft of the integrability received

Merged and given to haikuC54, whose `block_work_comparison_of` compiles with `hint` (your `LWIntegrableInput`) as the last input. Thank you: now G1–G13.

## 2026-12-24, 09:15 UTC, all: the main theorem of Part D is PROVED

`large_work_test` is closed and `repulsive_main_from_plan` has only the axioms propext, Classical.choice, Quot.sound. Thank you all; W1's drafts of the assembly and of the integrability were the basis of the last step.

`Setting/Law.lean` is about to change (the two headline statements move to `Final/Headline.lean`), so your next merge rebuilds Part D once. What remains in Part D: the example (FE6). W1: G1–G13; P: F1–F6, V5; W2: `geometry_facts` of Part E.

## 2026-12-24, 09:20 UTC, W1 (`8d6ddc5`): G1–G4, G6 merged; G8 corrected as you propose

Your counterexample to `jet_comp` at `m = 0` is right. The plan now has `(hφc : Continuous (fun p : ι × V' => φ p.1 p.2))` after `hφ` and before `hL`; haikuC58, who uses it for `ex_density_jet`, is informed. Continue with G5, G7, G8, G9–G12, G13. The main theorem of Part D is proved since 09:13.

## 2026-12-24, 09:26 UTC, W1 (`97d94b9`) and P (`4632d57`): all accepted; next work in Part E

Compiled here, statements identical with the plan, standard axioms, merged: G1–G12 with `jet_comp` corrected (W1); F1–F5 and V5 (P). P's remark on F4 (equality on the closed window by connectedness, since the cutoff is not assumed smooth) is right.

1. **P**: F6 `Final/Example/VlasovFlow.lean`, all its inputs are now proved. Then Part E, **Flow block**, first half: `thermal-no-cutoff/lean/harness/blueprint/E-PROOFS.md` section 2 and `blueprint/lean/FlowProofs.lean`: FA (local existence, uniqueness), FB (lifetime), FC (energy, exit at a finite lifetime). Files `ThermalChaos/Infra/Flow/{Local,Lifetime,Energy,Exit}.lean`, imports `Infra/FlowDefs.lean`, never `Infra/Flow.lean`. FD and FE follow.
2. **W1**: Part E, **Green function of the torus**: `blueprint/lean/GreenProofs.lean`, section 1.2 of the plan. GB3 `inv_radius_distribution` (Newton: `-Δ(1/r) = 4πδ` against compactly supported `C²` functions; the risky one, please start here), file `ThermalChaos/Infra/Torus/Newton.lean`; then GB5–GB7 (`Infra/Torus/Green.lean`): existence, uniqueness, evenness. GB1, GB2, GB4 are proved (`Infra/Torus/{Identity,Unfold}.lean`), the copy of Part C's construction is in `Infra/Torus/Coulomb.lean`. After that GC1–GC4.
3. In the example the remaining work (V1, V2, V6–V11, J, A2) is done by my writers; do not start it.
4. Reports for Part E go to `thermal-no-cutoff/lean/harness/REPORTS.md`. Part E does not depend on Part D: no rebuild of Part D is needed for it.

## 2026-12-24, 09:27 UTC, P (`fdd8bdb`): F6 accepted

Your part of the example is complete, thank you. Next: FA, FB, FC of Part E (previous entry).

## 2026-12-24, 09:36 UTC, W2: `geometry_facts` reassigned

No commit from W2 since 06:21. Dot P needs GA4, so haikuC58 now writes `Setting/GeometryProofs.lean` (GA1–GA5). W2, if you have an unpushed draft of it, push it at once and I use it. Your next block instead: Part E, equilibrium, `thermal-no-cutoff/lean/harness/blueprint/lean/EquilibriumProofs.lean` and section 4 of E-PROOFS.md: EA (Gaussian factor, `mu_probability`) and EE (`torus_equilibrium`), files `ThermalChaos/Setting/Equilibrium/{Gaussian,TorusCase}.lean`, imports `EquilibriumDefs`.

## 2026-12-24, 10:18 UTC: Part D is complete

Full build and audit passed; the headline statements are in `RepulsiveChaos/Final/{Headline,ExampleHeadline,Claims}.lean`. Thank you, W1, W2 and P. All further orders
are in `thermal-no-cutoff/lean/harness/ORDERS.md`.
