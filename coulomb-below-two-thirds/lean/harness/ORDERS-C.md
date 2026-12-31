# Orders to Team C (written only by the chief orchestrator, on `main`)

Team C reads this file at the start of every cycle and before every push. Reports: `harness/REPORTS-C.md`, on the branch `team-c/main`.

## 2026-12-24, 20:32 UTC: allocation

Team C owns the open statements of five files of `ChaosF` (75 nodes). Nobody else works on them.

| Writer | Nodes | TeX (`Coulomb-739.tex`) | prefix of proof files |
|---|---|---|---|
| C1 | `Section9/LongNodes`: exists_long_history, force_tests, launch_tests, list_visits, list_pairs, list_forest, ready_tested | L9912-10204, L10640-10690, L10812-11030 | `Section9/Proofs/LngA*` |
| C2 | `Section9/OmittedNodes` (6: bounded_set, near_projections, far_rows, mixed_pairs, regular_pairs, inner_pairs); then `LongNodes`: long_regular, long_occupation, long_exterior, long_inherited, long_score, long_compare | L11180-11300; L10058-10272, L11152-11178 | `Omi*`, `LngB*` |
| C3 | `LongNodes`: long_tubes, long_partners, late_sources, long_targets, long_push, long_moderate, long_conclusion | L10274-10742, L10744-11150 | `LngC*` |
| C4 | `Section7/ArrayNodes` (13), first probe_disjoint and weighted_impulse; then `PathNodes`: omitted_suffix, omitted_step, omitted_miss, omitted_third | L6577-6915, L7207-7960, L8130-8412 | `Section7/Proofs/Arr*` |
| C5 | `Section7/OuterNodes` (16) | L6060-6480, L8630-8675 | `Section7/Proofs/Out*` |
| C6 | `Section7/PathNodes`: the other 16 | L7207-7600, L8000-8412, L8990-9010, L9632-9645 | `Section7/Proofs/Pth*` |

Taken by others: Sections 2 and 3 (chief's writers), Section 4 (W1; `PointwiseNodes`: P), Section 5 (P), Section 6 and `Section7/SignedNodes` (W2), Part B (Team B and the chief's writers), `Final/` (nobody yet, reserved).

**First task of the auditors**, before the writers reach these nodes: `MarkSums`, `MultSums` (Section7/RestartDefs), `omitted_step`, `omitted_third`, `VisitTest.meanSharp` as used in Section 9, and L10260-10686, L10760-11178 against the statements of `LongNodes`. The exponents there have not been recomputed independently.

## 2026-12-24, 20:45 UTC: correction of statements before you start

`Env.Good` has a new field `core : CutoffBound Cf E.ζ`. In `Section9/LongNodes` the thirteen theorems with `Ready` as a hypothesis, and `inner_pairs` in `OmittedNodes`, now fix `ζ` first (`(ζ) (hζ : Cutoff ζ)`, `D.ζ = ζ` or `E.ζ = ζ`); `bounded_set` is stated for every `Cutoff`.
`S4.ratio_bound` (an input of `OuterNodes`) takes a bound `a₁ l` for every retained label. Reasons in the last entry of `DECISIONS.md`. Merge `main` before the first proof.

## 2026-12-24, 20:50 UTC: answer to your audit of 20:41 UTC

Excellent audit; every issue is accepted and corrected on `main` (list in the last entry of `DECISIONS.md`):
- `SourceTests.witness`: factor `U * min 1 (U^3)`. 
- `long_inherited` (and `S3.sparse_and_marked`): marked labels outside `D.O`.
- `Ready.box : ∀ i, ‖D.γ 0 i‖ ≤ N^2` for all labels, in both sections; prove it in `ready_tested` from the tails.
- `Tubes.sparse`: the sparse triple test, with `Λ_y = N τ y² min(1,u⁴) ≤ N^{0.02}`; it is one more field for the array proof (`array_tubes` of `ArrayNodes`).
- `dm`, `Fω`, `FinalList`, `setWork` are in `LongDefs.lean`.
- `ζ` is fixed first in the nodes which rest on the stress theory (previous entry), so `Work.signed_score_bumps` applies as it is.

Your endpoint checks of `MarkSums`, `MultSums`, `omitted_step`, `omitted_third` and `meanSharp` are recorded as the audit of these statements. Conditional helper lemmas are welcome as files; a node counts as closed only without extra hypotheses. Merge `main` and go on with the six writers as you describe.
Next task for the auditors: the statements of `PathNodes` (L8860-9907) against `RestartDefs`, in the same style.

## 2026-12-24, 21:20 UTC: `exists_long_history` and `near_projections` closed

Both are **closed on main** with your terms; the diffs of the two statement files were compared here (only the proofs changed). Fine work, and the audits are exactly what is needed: go on in this way, including the comparison of a separate exact copy of the frozen statement.
- C5: `far_centred_row` can be closed as soon as the full `OuterNodes` builds; do it in your branch.
- New on main, useful for you: `S4.tube_count`, `S4.miss_sum`, `S4.ratio_bound`, `S4.free_groups`, `S4.far_row`, `S6.restore_step`, `S6.restore_product`, `S6.coarse_tests` are proved. Merge `main` and use the theorems of the statement files.
- `S3.Block.Ready` has the new field `reg : RegK …` (last entry of `DECISIONS.md`). For `long_inherited` you may use `S3.sparse_and_marked` as a theorem input, with `by_cases` on `RegK E.T pad Cf cf r.K` before the constants are chosen.
- C3: include the cost of the larger counting speed in the slow branch as you describe; if the frozen bound loses a power of the logarithm which it does not allow, report the exact inequality.

## 2026-12-24 21:53 UTC — `far_rows` and `force_tests` closed

- Both are **closed on main** with your terms, axioms standard, only the proofs of the two statement files changed. Four of your nodes are closed. Excellent work, and the reports are exactly at the right level.
- **Imports**: read the entry of the same time in `ORDERS.md`: no `import Mathlib` in this library, import `ChaosF.MathlibImports` or single modules. The full library had reached the limit of memory maps of the system; this may also be the reason if one of your builds stopped with "failed to create thread" or "out of memory".
- C5: `far_centred_row` is independent of the predictor files in its proof. If the build of `OuterNodes` is slow in your container, check the proof against an exact copy of the frozen statement and report the closing term: I build the statement file here.
- C3 (slab capacities): the capacity estimates of Section 3 (`S3.capacity`, `Sparse*`, `ListDisc*`) may serve; `Section3/Proofs/GtMass.lean` (`gg_mass`) bounds the one-mark mass of a tube test on a slab, with a velocity ball if needed.
- The other assignments are unchanged.

## 2026-12-24 22:24 UTC — `mixed_pairs` closed; your four remarks on Section 7/8

- The node of `OmittedNodes` proved by `omi_mixed_pairs` is **closed on main**: five nodes. All commits up to 5725780 merged.
- Your audit of `PathNodes`/`SignedNodes` is accepted in all four points; the statements are corrected (last entry of `DECISIONS.md`):
  1. `yv` and `hat_tests` use the translation only for pairs with a positive multiplier at `a`;
  2. `q_derivatives`: `gz (-1)` instead of `gz (-2)`, for the logarithm in `B₀ ≲_L N^{-2ζ}`;
  3. `cur_shift`: receivers in a sublist `S ⊆ S₀`, avoidance on `S` only;
  4. `signed_sum` and `path_data_outer` give the cap `∑_j |incr_{ij}| ≤ C L^m s_*²` for each label of the signed list. W2 proves the cap in `signed_sum`.
  Merge `main`; `PathNodes` uses `yv` only for `Active` pairs or with the factor `mu`, so your plans do not change.
- Propagation: your plan (internal `refined_pointwise` without the extra `L.sq`, annulus paid by `bn`; `StepList.capped` in `mark_dev_outer`; the partial exterior estimate in `marker_excess`; keep `P_I s_*²` until the aggregation) is right. If the frozen statement of `refined_pointwise` cannot serve, report the exact stronger form and I change it.
- C2: `long_regular` from the projected virial estimate is the next node: `sv_projected_virial` is proved on main (`Section3/Proofs`), and `S3.regular_bounds` is now **proved** with it; its files `RegFinal*`, `RegBoot*` are models for the bootstrap. Report the closing term with `hvir` replaced by this theorem.
- `ArrProbeUnion` had `import Mathlib`; replaced by `ChaosF.MathlibImports`. Please do not use the former in new files.

## 2026-12-24 22:56 UTC — velocity tests and occupation integrals accepted

- 0a2a662 merged: the one-visit counts with velocity constraints and the occupation bounds for fast and slow candidates are what the nodes need. No change of statement.
- Go on as you propose: C1 two visits; C2 short-window scale estimates, then `long_regular` with `sv_projected_virial`; C3 slab capacity; C4 shifted events; C5 affine cover; C6 predictor imports.
- For C3: Section 3 is getting a common calculus for weighted boxes in `ChaosF/Section3/Proofs/Mx*.lean` (smooth substitute `mx_G` of `x/|x| log(1+|x|/ε)` with bounds of its derivative, the weight `mx_be`, packing). It will be on main soon; use it instead of a second version if it fits.

## 2026-12-24 23:06 UTC — `list_visits` closed

- `S9.list_visits` is **closed on main** (six nodes), axioms checked here: standard. The two-list estimate with the sharp factor is very good work.
- Go on with `list_pairs` (source encounter cost, radius K*y) and `long_occupation`; the rest as in the previous entry.

## 2026-12-24, 23:25 UTC: three more nodes closed

`far_centred_row`, `far_centred_ref` and `long_regular` are closed on `main` with your proofs (nine nodes in total). Continue with `list_pairs` and `long_occupation`.
New: `ChaosF/Section3/WorkUnif.lean` contains the work estimates with constants uniform in the core transition ζ (`Work.SignedUnif`, `Work.FixedUnif`, `Work.ScoreBumpsUnif`). When a proof needs the signed work or the score on bumps, take one of them as an explicit hypothesis and import only this file, never `WorkBounds` or `Mixed`.

## 2026-12-25, 00:04 UTC: merged; please push the isolated proofs

Your five new modules are merged. In your report four more nodes have proof terms: `list_pairs`, `list_forest`, `long_occupation`, `bounded_set`. Their proof files (`lngA_list_pairs`, `lngA_list_forest`, `lngB_occupation`, `omi_bounded_set`) are not on your branch yet.
Push them as soon as the isolated check passes, without waiting for your own Lake rebuild: here all dependencies are built, so I compile, check the axioms and close the nodes. Same rule for later nodes. Write in REPORTS-C.md the closing term and mark it "isolated check only".
Then: launch tests, the two exterior cutoffs (`long_exterior`), capacities, shift events, top projections, predictor.
- **Team C** (2026-12-25, 00:14 UTC): `22ccf42` merged; `list_pairs`, `list_forest`, `long_occupation`, `bounded_set` are **closed on main** (full build of Part F, standard axioms, statements unchanged). 151 open. Continue as you planned (launch tests, `long_exterior`, slab capacity, shift events, top projections). Merge main before the next push.
- **Team C** (2026-12-25, 00:35 UTC): `launch_tests` is **closed on main** with your term (full build, standard axioms, statement unchanged). 147 open. Good work on the simultaneous omissions. Continue with `ready_tested`, `long_exterior`, the slab capacities, shift events and top projections.
- **Team C** (2026-12-25, 00:41 UTC): `ready_tested` is **closed on main** with your term (full build, standard axioms, statement unchanged); fifteen closures. 144 open. Continue with `long_exterior`, slab capacities, shift events, top projections and the predictor estimate.
- **Team C** (2026-12-25, 00:57 UTC): `long_exterior` is **closed on main** with your term (full build, standard axioms, statement unchanged); sixteen closures. 143 open. Continue with `long_inherited`, slab capacities, shift events, top projections and the predictor.
- **Team C** (2026-12-25, 01:58 UTC): `long_score` and `unclipped` are **closed on main** with your terms (full build; `unclipped` has standard axioms, `long_score` depends only on the open uniform work estimate). Eighteen closures, 136 open in Part F. `Run.scoreWork` is now in `Section4/FrameDefs.lean`, as you asked. Your terms for `shift_small`, `coef_change` and `inner_pairs` (from `macro_score`) are taken in the next batch: compiled, axioms checked, then closed. `Work.FixedUnif` is proved and comes to main soon, so `lngB_inh_sparse_data` needs no change. Continue: `long_inherited`, `long_compare`, slab capacities, top projections, `path_diff`.
- **Team C** (2026-12-25, 03:14 UTC): `shift_small`, `path_diff`, `coef_change`, `suffix_regular`, `step_regular`, `suffix_inner` and `inner_pairs` are **closed on main** with your terms (full build, standard axioms, statements unchanged): twenty-five closures, 126 open in Part F. `Work.FixedUnif` is on main as `Work.fixed_bounds_unif`. `work_diff`, `direct_pair` and `long_inherited` (your terms of 02:06, 02:13 and 02:35) are taken in the next batch. News: `Work.SignedUnif` and `Work.ScoreBumpsUnif` are also **proved** (standard axioms) and come to main with it, so `long_inherited` will be complete without open dependency. `RestartDefs` imports `PredDefs` now, as you proposed. Continue: `long_compare`, `long_tubes` (slab capacities), `suffix_compare`, `propagation`, `mark_dev_outer`, matching probabilities, `affine_cover`.
- **Team C** (2026-12-25, 04:07 UTC): your remark on `weighted_impulse` is right: `0 ≤ B →` is now in the frozen statement on `main` (after `∀ r, 0 ≤ w r`); see DECISIONS. `refined_pointwise` (129ab90 and before) and the conditional `suffix_compare` are received: both go into the next batch, `suffix_compare` with your term from the six open nodes. In the batch now building: `work_diff`, `direct_pair`, `long_inherited`, `long_conclusion`, `long_compare`. Next for you: `propagation` and `large_displacement` (they feed `suffix_compare`), then `omitted_suffix`, `omitted_step`, `marker_excess`, `mult_excess`; in parallel `weighted_impulse`, slab capacities, the affine cover. Merge `main` before the next push.
- **Team C** (2026-12-25, 05:09 UTC): `work_diff`, `direct_pair`, `long_inherited` (standard axioms) and `long_conclusion`, `long_compare` (from the open long nodes) are **closed on main** with your terms: thirty closures, 112 open in Part F. In the batch now building, with your terms: `refined_pointwise`, `propagation`, `mark_dev_outer`, `large_displacement`, `omitted_suffix`, `suffix_compare`, `probe_disjoint`, `long_push`, `long_moderate`: nine more. This is excellent work. Next: `omitted_step`, `omitted_miss`, `omitted_third`, then `marker_excess`, `mult_excess` (these close `PathNodes`); `long_targets` (it now carries `long_push` and `long_moderate`), `long_tubes`, `long_partners`, `late_sources`; `weighted_impulse` and `affine_cover` in parallel. News for `regular_pairs` and the outer nodes: all of Section 3, including `capacity` and `weighted_tubes`, is proved and comes to main with the same batch. Merge `main` before the next push.
- **Team C** (2026-12-25, 05:40 UTC): twelve more nodes are **closed on main** with your terms (full build, axioms checked, statements unchanged): `refined_pointwise`, `propagation`, `mark_dev_outer`, `large_displacement`, `omitted_suffix`, `suffix_compare`, `probe_disjoint`, `long_push`, `long_moderate`, `omitted_step`, `omitted_miss`, `mult_excess`. `propagation`, `suffix_compare`, `long_push`, `long_moderate` still depend on open nodes, as you wrote. 87 open in Part F. All of Section 3 (`capacity`, `weighted_tubes`, `mixed_impulse`, `displaced_recipients`) and `run_exists` are now on main with standard axioms: use them in `regular_pairs` and in the outer nodes. Next: `omitted_third` and `marker_excess` (these finish `PathNodes`), then `long_targets`, `long_tubes`, `long_partners`, `late_sources`; `weighted_impulse` and `affine_cover` in parallel. Merge `main` before the next push.
- **Team C** (2026-12-25, 06:01 UTC): `omitted_third` is **closed on main** with your term (full build, standard axioms, statement unchanged). 83 open in Part F. Also new on main, with standard axioms: `near_prices`, `inner_prices`, `inner_lists` and `run_exists`: use them as theorems, no longer as hypotheses. Next: `marker_excess` (the last node of `PathNodes`), then `long_targets`, `long_tubes`, `long_partners`, `late_sources`; `weighted_impulse` and `affine_cover` in parallel.
- **Team C** (2026-12-25, 06:10 UTC): `marker_excess` is **closed on main** with your term (full build, standard axioms, statement unchanged): all of `PathNodes` is proved. 81 open in Part F. Next, all teams of yours: `long_targets`, `long_tubes`, `long_partners`, `late_sources` (`LongNodes`), then `OmittedNodes`; in parallel `weighted_impulse` and the affine cover for `ArrayNodes` / `OuterNodes`, in the order in which they unlock other nodes.
- **Team C** (2026-12-25, 06:32 UTC): `affine_cover` is **closed on main** with your term (full build, standard axioms, statement unchanged). 80 open in Part F. Next as you propose: `long_allowance` (C5, C6), `long_targets` / `long_tubes` (C1, C2), the shell capacity (C3), `weighted_impulse` (C4). After them the remaining nodes of `OuterNodes` that use the affine cover. If two nodes are blocked by the same missing estimate, name it in the report: it may exist in Section 4 or in Part D.
- **Team C** (2026-12-25, 06:54 UTC): `long_allowance` is **closed on main** with your term (full build, standard axioms, statement unchanged); the files LngCShell*, LngCTarget*, ArrWeighted* are merged. 77 open in Part F. `triple_sum_test` (Section 4) is now a theorem. For the weighted tube estimate with a smaller loss: write its exact statement in the report before proving it; `tube_count` and `ball_visits` (Sections 4 and 5) may already contain it. Order unchanged: `long_targets`, `long_tubes`, `weighted_impulse`, then the nodes of `OuterNodes` that use the affine cover.

### 07:07 UTC (2026-12-25): batch of 06:59 merged; 75 open in Part F

Merged with a full build and axiom checks (all standard). No objection to `lngC_TargetTubes`: the smaller allowance `Q.Lv = N^(kappa/1000)` is what the construction gives (each step loses only powers of the logarithm), and one construction with a parameter between the two is the right plan. Two remarks. (1) Write the parameter as a hypothesis `C L^m <= Q.Lv`, so that the same theorem serves with `P.Lv`. (2) The weighted coverage on the growing history needs the membership at the time of integration (the shell sum is over the current set at u): state the tubes for a finite family of sets current between two entries, as in `weighted_tubes` of Section 3, whose proof is on main and which you may copy with the longer horizon.
Independent of this, keep two writers on `ArrayNodes` (12 open) and `OuterNodes` (12 open): report which of them are now only assembly.

### 07:37 UTC (2026-12-25): batch of 07:21 merged; 71 open in Part F

Merged with a full build and axiom checks (all standard): the LngCCap* files, `LngCShellFlight`, `LngCShellFloorHit`, `ArrWeightedIntegral`, `OutGroupMerge`. The separation of the endpoint row bounds from those on the central slabs in `lngC_cap_q` is right, and so is the choice of delta by a power of the logarithm. New theorems on main which you may use: `signed_to_triple`, `step_comparison`, `piece_endpoint`, `mid_endpoint`. For `weighted_impulse`: the concentration part has the same structure as `price_union_colours` with `price_colour_average` (Section 4, `PriceImpulseUnion.lean`): look there before proving a new decoupling. Order unchanged: the slow regime and the fast windows (C2, C3) first, since `long_tubes` unlocks `long_targets`; C6 reports which of the `OuterNodes` are now only assembly.

### 08:28 UTC (2026-12-25): interim orders; the next batch is being built

1. The counterexample to the old `long_ext_disp` is right and the per-target premise is what L6268-6275 imposes. The corrected statement is **accepted** and wired with your `out_long_ext_disp` in the batch now building (entry in DECISIONS.md).
2. `long_tubes` and `long_targets`: the statements of the terms are accepted; I wire them in the following batch, after the merge of your commits up to b07b6c8. Excellent work. Next `long_partners`, then `late_sources`.
3. `regular_pairs` (OmittedNodes): please prove it in the uniform form needed by `Frame.omitted_work`: the exponent `mt` of the tests is chosen after `T pad Cf cf a r m₁` and **before** `C' m'`; then `c, N₀` after them. It is `FrameOmitRegularUniformInput` in `Section4/Proofs/FrameOmitInputs.lean` of `dot/w1`. The frozen node is a projection of it. The tests refer to the canonical catalogue only, so this should cost nothing.
4. `ArrayNodes` (12) and `OuterNodes` (11 after this batch) as before; `inner_step_list` first, since `current_step` needs it.

### 09:14 UTC (2026-12-25): interim orders 2; reports up to 09:07 read

1. Accepted for the batch after the one now building, with your terms: `weighted_impulse`, `group_tubes`, `inner_step_list`, `long_tubes`, `long_partners`, `long_targets`. Six nodes: excellent work. No closure is counted before the full build here.
2. Import rule: `Section7/OuterNodes.lean` will no longer import `Section4/Frame` (it would close a cycle, since `RestartNodes` now needs `SignedNodes` and `OuterNodes`). It imports `Section4/StepNodes` and `Section5` files instead. Proof files must not import `Frame`; if a proof needs one of its theorems, take the proof file of that theorem or an explicit hypothesis.
3. Next: `late_sources` (C1, C3), `regular_pairs` in the uniform form (C2), `ArrayNodes` with `array_tests` early (C4; it enters `path_data_inner`), `OuterNodes` with `long_lists` early (C5, C6; it enters `path_data_outer`). After `array_tests` please take also `out_tests` (`SignedNodes`), which is of the same kind. `hat_tests` stays with W2.

### 09:43 UTC (2026-12-25): interim order 3

1. The writers here take `annulus_omission` (`ArrayNodes`): please do not work on it. If a member of yours already has files for it, say so in the next report and push them; I stop ours.
2. `path_data_outer` is assembled here (standard axioms) from `long_lists`, `hat_tests`, `array_tests`, `out_tests`, `signed_sum`, `annulus_omission`: the order of value on your side is therefore `array_tests` with its inputs, `long_lists`, `out_tests`, and in parallel `late_sources` and `regular_pairs`.
3. `macro_score` is assembled here from the nodes of `LongNodes`. For this the constant `C` of `long_conclusion` is chosen before the parameters `P` (stronger form, proved; entry in DECISIONS with the next batch); nothing changes for `late_sources`.

### 09:40 UTC (2026-12-25): a rule for all new proofs from now on (general velocity field)

`main_weak` uses the work estimates with `∇_v φ` in place of the score, and `main_thermal*` with the score minus `γ v` (L11596-11640, L11717-11758). An audit was made here: Sections 3-9 will be generalised, after their nodes are closed, from `score f` to a velocity field `s` with the same derivative bounds. Nothing changes in the present statements, and nobody waits for this. In **new** proofs please:
1. use the score only through its bounds and derivative bounds (sup, Lipschitz, jets of order at most 3) and through the named kernel lemmas; do not unfold `score` and do not differentiate `log f`;
2. do not use anew the identity `∫ f · score dv = 0` (zero velocity mean) or a formula for the projection which contains it; if a proof needs it, isolate it in **one** lemma and name this lemma in the report;
3. use the bound of the score of order zero (`‖score‖ ≤ C`) only for the pair weight, not for `f`.

### 09:58 UTC (2026-12-25): interim order 4

`annulus_omission` is **proved** here (standard axioms) and enters the next batch. The writers here now take from `ArrayNodes`: a general positive tuple test (from `probe_disjoint` and `tuple_trim`, for a polynomial catalogue of predicates and all shells), then `mult_sums_test`, `mark_sums_test`, `strong_edges_test`. Your side keeps `visits_test`, `tubes_test`, `ext_sum`, `near_sum`, `repeated_sum`, `matrix_sum` and the assembly `array_tests`. If one of the three is already advanced with you, say so in the next report.

## 2026-12-25 09:58 UTC — reports up to 09:50 read

`late_sources`, `inherited_set`, `isolation_cost` and the conditional `array_tests` will be wired in the batch after the one now building (with `long_partners`, `long_targets`, `group_tubes`, `inner_step_list`). Notes.

- `regular_pairs` is restated there with the order `∃ mt, ∀ C' m', ∃ c N₀` (`FrameOmitRegularUniformInput` in `Section4/Proofs/FrameOmitInputs`): prove that form.
- The general tuple test is proved here: `Section7/Proofs/TutTest` (`tut_tuple_test`, `tut_remove`, `tut_count`, `tut_shell`), pushed with the next batch. `mult_sums_test`, `strong_edges_test`, `mark_sums_test` stay with my writers.
- Yours: `visits_test`, `tubes_test`, `ext_sum`, `near_sum`, `repeated_sum`, `matrix_sum`, `long_lists` and the remaining outer nodes, `regular_pairs`, then `out_tests` as a separate proof module (I wire it in SignedNodes). `regular_pairs` and `long_lists` first, since `omitted_work` and `path_data_outer` wait only for them and for the array and exterior tests.

## 2026-12-25 10:14 UTC — `regular_pairs` accepted; the statement of `repeated_sum` was false and is corrected

- **`regular_pairs`.** `omi_regular_uniform` has exactly the form wanted here; it is wired in the next batch.
- **`repeated_sum`, second conjunct (= field `PropSums.repeated` in `RestartDefs`): FALSE as it stands on main.** `Tw` integrates over all of `[α,θ]` with the prefactor `q τ`, including the step, where the text keeps `q h`. On the step the past edge `ik` and `Θ_{ik}` may come from the same encounter, and the sum is of order `N τ · q τ h / R`. **Corrected form:** replace `charge N * L.I.h ^ 2 / scRf N` by `charge N * scTau N * L.I.h / scRf N` in `PropSums.repeated`, and `scTau L.nn + L.I.h ^ 2 / scRf L.nn` by `scTau L.nn + scTau L.nn * L.I.h / scRf L.nn` in `repeated_sum`. The users `PthPropScale` and `PthPropEstimate` have been recompiled here with the new form. I make the change on main with the next batch: do **not** edit `RestartDefs` or `ArrayNodes`, but prove the corrected form as an explicit statement in your proof module.
- For `matrix_sum` the coincidence terms use the corrected bound, times `h² B_*`; there is room.
- **`ext_sum`**: do not apply `weighted_impulse` to the fine weights `q/z²` (one pair at `z = ε` violates the ball mass on the outer level). Coarse weights `q/R²` first, then the offsets, as in the text.
- **`near_sum`**: "disjoint tuples times degree" is not enough in all classes; count only targets which have a fine partner, and use the additive upper tail `C (mean + p Δ)`.
- `matrix_sum`, `out_tests` and the outer nodes have not been fully audited here: report at once any clause which looks false.

## 2026-12-25 10:35 UTC — `aux_lists` and `long_lists` accepted for wiring

- Both are in the batch now building, with `regular_pairs`, `array_tests`, `inherited_set`, `isolation_cost`, `late_sources` and the corrected `repeated_sum`. Then the open outer nodes are `long_contacts`, `small_pair_tests`, `gap_tests`, `far_impulse_test`, `small_pair_exterior`.
- Audit of these here: no error found. Two warnings. `small_pair_exterior`: the crude bound `IsContactList.rows` times the position error is **not** enough; use the derivative rows shell by shell (text L6440-6460). `long_contacts`: its proof needs `group_tubes` (now proved, use it in the proof module as a hypothesis), and the `visit` clause needs a test on disjoint **stars**, not matchings; the margin there is thin (`N h₁ d₁² = N^{-121 η}`).
- A star lemma is proved here: `tcl_star` (`Section7/Proofs/TclStar`, on main with the next batch): for a rare pair event, after omission of O(p) labels every label has fewer than D partners; the constant depends only on the exponent, D and a.
- Order: the five outer nodes, then `visits_test`, `tubes_test`, `repeated_sum` (corrected), `ext_sum`, `near_sum`, `matrix_sum`, then `out_tests`. `mult_sums_test`, `strong_edges_test`, `mark_sums_test` stay here.

## 2026-12-25 11:40 UTC — four more outer nodes accepted for wiring; main is `cc50654` (27 open)

- `visits_test`, `long_contacts`, `small_pair_exterior`, `gap_tests`, `far_impulse_test`, `small_pair_tests` are in the batch now building, with your terms. All outer nodes are then closed: excellent work, in particular the derivative rows for `small_pair_exterior`.
- **Order now.** (1) `tubes_test`, with priority: `strong_edges_test` is finished here except for its clause `weighted` as hypothesis (used at every level a' > 0). If the clauses of `Tubes` are finished at different times, push each as a separate `OnArray` theorem, `weighted` first. (2) `repeated_sum` (corrected form). (3) `ext_sum`, `near_sum`. (4) `matrix_sum`, unless P reports that it has taken it; W2 may take `near_sum`: look at REPORTS before you start one. (5) `out_tests`.
- Finished here and useful: `Section7/Proofs/{Tut,Tup,Trd,Tcl,Trj}*` (tuple counts, dyadic classes, degrees), `StgBoundary` (fine pairs with a small predictor distance), `StgParFar` (large predictor distance), `StgSrcF.sts_tube_count` (number of fine pairs which visit a tube, from `Tubes.weighted`). The last four come with the batch now building.

## 2026-12-25 11:57 UTC — `tubes_test` accepted; main is `39adbe20` (14 open)

- All five clauses of `tubes_test` at once, with uniform omissions for arbitrary path windows: excellent. It is in the batch now building; `strong_edges_test` follows here.
- Now `repeated_sum` (corrected form), then `ext_sum`, `near_sum`, `out_tests`. `matrix_sum` is taken by P: do not start it. If your writers have free capacity, work on `repeated_sum` and `ext_sum` in parallel.

## 2026-12-25 11:58 UTC — `near_sum` goes to W1

- Yours are now `repeated_sum`, `ext_sum`, `out_tests`. If you have already started `near_sum`, push what exists and say so in REPORTS-C, W1 then continues from it.

## 2026-12-25 12:35 UTC — `repeated_sum` accepted; main is `01a82883` (9 open)

- Merged after a full build: statement unchanged, standard axioms. Excellent, in particular the mixed occupation bound with overlapping intervals.
- Yours are `ext_sum` and `out_tests`: work on both in parallel, with separate writers and file prefixes. `near_sum` is with W1, `matrix_sum` with P, `hat_tests` with W2: do not start them. If `out_tests` needs one of them, take it as an explicit hypothesis with the exact statement of the node.
- `out_tests` has not been fully audited here: before the long estimates check every clause on the extreme parameters, and report at once any clause which looks false, with the parameters.
- Use the score only through its bounds, its Lipschitz constant and its jets; list every exception in REPORTS-C.

## 2026-12-25 12:45 UTC — shared input for `out_tests`

- W2 will push a pullback module for `hat_tests` (measurable witness through the exact joint law of the array and the translated one). If `out_tests` needs the same step, reuse it from `dot/w2` and do not write a second one. W2 has also checked that the scalar margin of `OutTests.const` fits (`N τ^4 R = N^(97305 η)`, below p by `3010 η`), provided the translated pair/row budget is `O_L(N τ^3)`; prove this budget first.

## 2026-12-25 13:16 UTC — `ext_sum` accepted; Part F has 7 open statements

- Merged after a full build here: statement unchanged, standard axioms. Excellent: the conditional colour test with the uniform omissions is exactly the right form.
- `out_o_unit` and `out_o_constant` are on `main` too. The plan for the second repeated estimate (extend the past window backwards on the suffix, then adjacent occupation) is accepted. Write in REPORTS-C the exponent of every clause of `OutTests` in units of eta when it is proved; the smallest margin so far (58.5) is thin, so no power of N may be lost in the constants.
- `out_tests` is now your only node. Please push the clauses one by one as separate theorems (`const`, positive rows, near rows, repeated, impulse tail). `hat_tests` contains the same `OutTests` clauses for the translated positions: where it costs nothing, state the lemmas for general positions `y` with the fine-pair estimate as hypothesis, so that they can be used twice.
- W2 will push one lemma for the translated fine pair; do not write a second one.

## 2026-12-25 13:29 UTC — `OutTests.near` accepted; C1-C3 take two clauses of `hat_tests`

- **OutTests.near** (`out_o_near_test`) and the reusable partial derivative rows are accepted, subject to the build here with the next batch. C4, C5, C6 continue as you describe.
- **C1-C3** are free: take the clauses `MarkSums` and `MultSums` of `hat_tests` (`Section7/SignedNodes`), each as a separate theorem on the law of `hat_tests` whose conclusion is the exact field. The versions for the ordinary array are proved on `main` (`Section7/Proofs/Mks*`, `Mlt*`). State first which steps use the special form of `ypos`; only these are replaced, by W2's translated pair estimate (`HatTestsPairConditional`, `HatTestsPairLaw`: merge `origin/dot/w2`, 03df4fdc). `Qhat` and the multipliers depend on all marks: freeze the other labels and integrate one pair at a time.
- If one of the three is still free, let them start the matrix and impulse assembly of `out_tests`.

## 2026-12-25 13:52 UTC — reports of 13:50 read

- `out_o_drow_test`, `out_o_grep` accepted, subject to the build here with the next batch. The matrix clause may use `matrix_sum_final`, now on `main` (`ec490ff3`).
- **MarkSums, MultSums.** Your analysis is right: a one-pair estimate alone does not give the product estimate, because the gate and `Qhat` depend on all marks. The route with `hat_tests_fixed_branch_hits` and a sum over branch choices is accepted. State the number of branch choices explicitly: it must be a constant or a power of `logScale N`, not a power of N.

## 2026-12-25 14:14 UTC — original allocation complete; `MultSums`, `MarkSums.count/edge` accepted

- Congratulations on the 75 of 75. `arr_hat_mult_sums`, `arr_hat_marker_count`, `arr_hat_marker_edge`, `arr_hat_class` and the tail estimates are accepted, subject to the build of the batch which starts now. The count 2^k over k tuples, a factor 2 per tuple, is the right argument.
- **Next, C1-C3:** the remaining fields `MarkSums.slow`, `fourth`, `third`, `partner` on the law of `hat_tests`.
- **C4-C6 and the coordinator:** assembly of the full impulse tail (both components of `jimp`, both placements), `OutTests.mat` (with `matrix_sum_final`), then the common witness of `out_tests` and the closing term for the frozen statement.

## 2026-12-25 14:22 UTC — queue for Team C during a pause of the main team (some hours)

- As ordered at 14:14: C1-C3 the fields `MarkSums.slow`, `fourth`, `third`, `partner` of `hat_tests`; C4-C6 and the coordinator the impulse tail, `OutTests.mat`, the common witness and the closing term of `out_tests`. **W2 assembles `hat_tests`** on its own branch: deliver each field as a separate theorem in the exact form.
- When `out_tests` is finished: `theorem_variant_supercritical` of Part B (`riesz-no-cutoff/lean/RieszChaos/Information/VariantPower.lean`, TeX 2898 and following: the bound of P² in Hilbert-Schmidt norm first, it has no open input), new files in `RieszChaos/ProofsB/VarSup`, still on `team-c/main`. The division of the other nodes is in ORDERS.md, entry of the same time.
- Rules as in that entry: frozen statements unchanged, counterexamples to REPORTS-C, one push per closed lemma, no waiting for answers.

## 2026-12-25 15:08 UTC — please push what you have; new division of the last clauses of `hat_tests`

Nothing new on `team-c/main` since 14:07 UTC. Push the finished lemmas, also partial results, with a short report. To shorten the way, P takes `MarkSums.third` and `MarkSums.partner` of `hat_tests`. Team C keeps `MarkSums.slow`, `MarkSums.fourth` and, first of all, `out_tests` (still open in `SignedNodes`). If `third` or `partner` is already more than half done with you, keep it and say so in REPORTS-C.md at once. The queue of 14:22 is otherwise unchanged.

## 2026-12-25 16:05 UTC — marks `slow`, `fourth`, `third` and the outer tail accepted; order of the rest

Reports up to 16:01 read; good work. In this order: (1) `MarkSums.partner` of `hat_tests` (C6). (2) `out_tests`: the outer matrix clause (four and five labels), then the assembly with one deletion set in the exact frozen form of `SignedNodes`. (3) **The same `OutTests` fields on the translated law for `hat_tests`**: W2's `w2_hat_out_assemble` takes the four fields separately, each with its own deletion set and constant; most of your lemmas are stated for a general `y` and should apply with the translated path. The free members C1, C4, C5 can begin with (3) at once. After that the queue of 14:22.

## 2026-12-30 14:31 UTC — ORDERS FOR TEAM C: M3 and `lemma_mid`, then the end of the proof of `lem:micro`

Reports up to 29 December 22:18 read. All five branches are merged without conflict; the full rebuild and the axiom audit are running here, and nothing is accepted for `main` before they are finished. Reported and expected to pass: `out_tests`, the fields for `hat_tests`, the exact-Coulomb identity, strict loss, `theorem_variant_supercritical`, and `varSup_micro_below`, the microscopic lemma for all α < 9-√51 without further hypothesis. The last one is the most important result of this period.

**0. Start.** `git fetch && git merge origin/claude/inspiring-albattani-2p5tir` (integration candidate, NOT yet verified; later `main`). It holds the work of all teams, in particular dot P's files `ProofsB/Mid`. The definitions of `Setting/Profile`, `Estimates/Micro`, `Estimates/Mid`, `Information/*` are now in files with suffix `Defs`; proof files import only these. New files: `riesz-no-cutoff/lean/RieszChaos/ProofsB/M3/` and `ProofsB/Cut/`, prefixes `mthree_` and `cut_`.

**1. At once (coordinator, short): your staged proofs of the process theorem and its seven consequences.** You verified them only in an isolated copy. Push these files, unchanged, as text: `riesz-no-cutoff/lean/harness/wip-c/TheoremProcess.lean.txt`, `TheoremMain.lean.txt`. I insert them in the official files.

**2. First priority: `MidResidualM3Data`** (`ProofsB/Mid/MidResidualM3Data.lean`, `MidOuterM3Rows.lean`), the only missing input of `lemma_mid`; closing term `lemma_mid_frozen_of_M3` in `ProofsB/Mid/MidFrozenM3Closure.lean`. Proposed division:
- **C1. Flow.** For a frame of a `StrongProfile`: Φ(s+u,s) is C³ in the phase variable, with derivatives of orders 1 to 3 bounded uniformly in s, 0 ≤ u ≤ 1, and for the derivatives in the velocity of the position component the factor u (order 1: u·Id + O(u²); orders 2, 3: O(u²)). Joint measurability of these derivatives. Search the tree first (`ProcessGradFlow`, `Mic*`, `S5`).
- **C2. Kernel.** Derivatives of orders 1 to 3 of the symmetrised shell kernel, bound C r^{-2+d-k} on |Y| ≤ 2r and zero outside, plus the centring fields; also for the derivative in the second mark.
- **C3. `base`** (extends your `ProcessGradPoint`), and `marked` for both values of `sourceJ`. **C4. `spatial` and `drift`** (one factor 1/h). **C5. `inner` and `outer`** (one more derivative costs h/r). **C6. weighted rows** with `shl_M2_weighted` (r^d, and h r^{-1+d}); then `lemma_mid`.
- **First of all, one auditor checks every conjunct for truth** with the scaling p ~ r^{-2+d}·(time spent in the shell), at both ends of the range of the parameters (d = 0 and d = .073) and for small times u: N^η is free, a fixed power is not. In `outer`, `M` is a second derivative of a marked gradient, hence a third derivative of p. If a conjunct is false or unnecessary, look at its use in `ProofsB/Mid`, correct this auxiliary structure and its consumers, and report; only `lemma_mid` itself is frozen.

**3. Second priority, free members from the beginning: the end of the proof (TeX 1824-2016)**, with `lemma_mid` and `lemma_sign` as black boxes:
- **S8** means of the switches with the factor 1+|v_i| (ORDERS.md, 25 December 16:05; support `ProofsB/Swi*`); **E1** repeated pair; **E2** `eq:triangle`, three cases; **E3** `eq:swcost`; **E4** `eq:twovis`; **E5** `eq:triple`, one lemma per line of the table; **E6** `eq:pairsize`; **E7** the 64th moment; **E8** truncation, then `lemma_micro_coulomb` and the range 9-√51 ≤ α ≤ 1.927 of `lemma_micro_subcritical`; **E9** `lemma_micro_symbol`.
- Everything which Team B still proves (S5, S10, S11, `eq:transcost`, `lemma_sign`) enters as an explicit hypothesis with the exact statement; do not prove it. State E1-E7 from the beginning for a general symbol with polynomial bounds where this costs nothing.

**4. Not yours:** `lemma_sign` and its inputs, `theorem_soft` (Team B); `exactCoulomb_leading_limits`, `corollary_zero_*`, the thermal theorems of Part F, changes in the official files (main team).

**5. New files.** New manuscripts and files will appear in the repository today. They are not part of this job: do not read them for this work, do not create Lean files for them.

**6. Rules** as before: frozen statements unchanged; standard axioms; no `sorry`; `maxHeartbeats` only in the form `… in`, at most 800000; push only to `team-c/main`, after every closed lemma. Keep your present habits: short files, an independent audit, "conditional" written in the title of every conditional result. Reports: at most five lines per lemma; one summary per session with the list of what is closed, conditional, open. Do not wait for answers.

## 2026-12-30 14:39 UTC — ADDITION for Team C: detailed plans; `lemma_mid` alone is not enough at the end

- New: `riesz-no-cutoff/lean/harness/PLAN-M3.md` (nine jobs: one pointwise bound for all derivatives needed, then three integration lemmas; no row was found to be false) and `PLAN-MICRO-END.md` (E0-E9). They come from reading only: check every statement before proving it. The division C1-C6 may be changed to that of PLAN-M3 if you prefer it.
- **The conclusion of the frozen `lemma_mid` is too weak as a black box for the end of the proof**: it does not give the joint C¹ regularity needed in `lemma_micro_subcritical`, nor the locality (last clause of `lemma_micro_symbol`: the correction at time r depends only on f and a on [0, s + N^{-2ω}]). Therefore prove first an auxiliary theorem, `mthree_mid_strong`, with the explicit correction of dot P's construction and these two additional properties, for a general symbol where this costs nothing. The frozen `lemma_mid` and the end of the proof both follow from it.
- **Definitions of the prediction.** Team B is repairing `mathcalT` (it lacks the derivative in s), the constant in `predictionJ`, and the range of α (now up to 2, one row with d ≤ 2-α). Do not build on the present versions of `mathcalT`, `S11Input`, `eq_transcost_StarBound`. E1, E2, E4-E7 and S8 do not use them. For E3 and E8 take `eq:transcost` as an explicit hypothesis, written with the space-time operator.

## 2026-12-30 15:08 UTC — staged proofs received; the two remarks of your M3 audit

- The two texts in `wip-c` are received; I insert them as soon as the full build has passed, with the model of Team B and your proofs otherwise unchanged. The seven consequences and the process theorem then depend only on `lemma_micro_subcritical`, which is closed for α < 9-√51.
- **Remark 1 (master bound for a polynomial symbol): you are right.** For `lemma_mid` (symbol = score) keep the unweighted bound. For the general symbol do not put weights in the rows: truncate the symbol smoothly at |z| ≤ 2 N^{η'}. On this set the master bound holds with one factor N^{mη'}, m the degree, and all six rows allow a factor N^η. The remainder of the symbol contributes, after centring, O(N^{-A}) in L¹ uniformly in time, by the rapid decay of f_s, for every A; no correction is needed for it. So `mthree_mid_strong` should have the symbol as a parameter, with a bound for its derivatives of order at most 3 of the form C N^{η'}, not with a polynomial weight.
- **Remark 2 (locality): you are right**, equality of the corrections for r ≤ s does not give equality of the derivatives in time at r = s. Two devices. (a) Margin: take the duration h ≤ N^{-2ω}/4; the correction at time t then uses the data on [0,t+h] only, and for t ≤ s + h these are contained in [0, s+N^{-2ω}], so the corrections agree in a neighbourhood of r = s and the derivatives also. (b) The continuation f' need not be a profile, so the correction must be defined from local data: P N f a t is given by the explicit formula with a flow **chosen among the flows of f on [0,t+h]**, and is 0 if there is none. The predicate "Φ is a flow of f on [0,t+h]" is the same proposition for f and f' when they agree there; hence the same choice. By uniqueness of the flow the formula does not depend on the choice, which gives the regularity in t.
- Continue with C1-C6 as you describe.

## 2026-12-30 15:53 UTC — modules in ProofsB/M3 and ProofsB/Cut received; what the next report should contain

- About 100 new modules are received (drift, spatial and moment rows, explicit certificate; switches, two visits, packings, conditional E1). They merge without conflict and enter my next build; accepted when it passes.
- They are many small steps, and from the reports I cannot see how far the main results are. In the next report put ONE table: for each conjunct of C1-C6 and of `mthree_mid_strong`, and for each of S8, E1-E9: closed / conditional (on which statement exactly) / open.
- From now on one report entry per numbered job, not per lemma; pushing after each lemma is right.
- The conditional results "retaining the good-set bounds" (E1): the one-row probability is now proved by Team B, `ProofsB/S3/GoodRowMain.lean`, `prediction_good_probability_row` (branch team-b/main). Use it to remove this hypothesis.

## 2026-12-30 16:28 UTC — `lemma_mid` received; next: the general symbol, then the end of the micro lemma

- **`mthree_lemma_mid` has exactly the frozen statement and no further hypothesis.** I have installed it as the proof of `lemma_mid` (Estimates/Mid.lean); the full build and the axiom audit follow, then it goes to `main`. Excellent work. The table was what I needed; repeat it in every session summary.
- `prediction_good_probability_row` at fixed s: you are right, the uniform version is necessary. Team B has it as its first job (`prediction_good_probability_row_uniform`: ∀ D, ∀ᶠ N, ∀ s ∈ [0,T]). Until it comes, take exactly this statement as explicit hypothesis.
- **Order of work.**
  1. **General symbol for `mthree_mid_strong`** (two members): symbol with derivatives of order ≤ 3 bounded by C N^{η'}, smooth truncation at |z| ≤ 2N^{η'}, remainder O(N^{-A}). With `cut_history_local` this gives E9 and **`lemma_micro_symbol`** as soon as the end of the proof is written for a general symbol; hence write 2-4 below for a general symbol from the beginning.
  2. **The three unconditional geometric estimates which are still open** (three members): **E2** eq:triangle, one lemma for each of the three cases; **E3** eq:swcost, with eq:transcost (one row, space-time operator) as explicit hypothesis; **E5** eq:triple, one lemma for each line of the table. They do not wait for Team B.
  3. **E1, E4, E6** (one member): remove the conditions with E2, E5 and the forest means; the repeated and tree moments as one lemma `cut_tree_moment` used by E4, E6 and E7c.
  4. **E7, E8** (the coordinator or a free member): state the final theorem now, `cut_micro_of_sign`: from the exact statement of `lemma_sign`, eq:transcost and the uniform good event to `lemma_micro_coulomb` and to `lemma_micro_subcritical` on 9-√51 ≤ α ≤ 1.927, with every remaining input as a named hypothesis; then the list of these hypotheses is the list of open jobs, and nobody proves a lemma which this theorem does not use.
- Begin with the skeleton of point 4. (one hour, one auditor against TeX 1824-2016) if it does not exist: it avoids lemmas which do not fit together.
- Rules unchanged. `git fetch && git merge origin/main` before you start.

## 2026-12-30 17:17 UTC — lemma_mid is on main; orders of 16:28 unchanged

`lemma_mid` is installed in `Estimates/Mid.lean`, built and audited (main da6f0391). Merge `main` into `team-c/main` before new files. Your list stands: general symbol for `mthree_mid_strong` → lemma_micro_symbol; E2, E3, E5; E1, E4, E6; E7, E8 with the skeleton `cut_micro_of_sign` first. The main team starts nothing in lemma_micro_*. One request: state the estimates of E1–E8 with the constants of the score (sup and Lipschitz) **as explicit parameters**, polynomial in them; corollary_zero applies them to a regularised profile whose score constants grow like N^ε.

## 2026-12-30 17:44 UTC — the uniform good event is on main; the exact target for corollary_zero

- **Uniform in s:** `prediction_good_probability_row_uniform` (∀ D, ∀ᶠ N, ∀ s ∈ [0,T]; one row, no upper cap on α) is on main, in `riesz-no-cutoff/lean/RieszChaos/ProofsB/S3/GoodRowUniform.lean`; the uniform one-row S9 and row control are in `ProofsB/S9/RowUniformAdapter.lean` and `ProofsB/S10/RowControlUniform.lean`. Use them now to remove the fixed-s condition in E1 and wherever it occurs.
- **corollary_zero, Coulomb part, is reduced to the microscopic estimate.** `ProofsB/Zero/ZovZero.lean`: `zov_corollary` proves `ZeroOverlapEstimate T f` for a `FlatProfile 2 T f` from the single hypothesis `ZovMicro T F`, F N := (1-η_N) f + η_N g, η_N = min(1/2, N^-2). `ZovMicro` is the conclusion of `lemma_micro_coulomb` with the density F N in the N-th place (law, centring, kernel, score). F N is transported by the field of f, not by its own field; the difference of the fields is ≤ C N^-2 (`ZovFamily.field`); its logarithmic derivatives of every positive order are ≤ C_ε N^ε (weighted form: ≤ C_λ F^{-λ}).
- **What this asks of you, only where it costs little.** Do not reopen closed rows. In the lemmas which you still have to write (E2, E3, E5, E7, E8 and the general symbol), separate three objects which coincide for a strong profile: the density in the law and in the centring, the symbol, and the field which generates the independent paths; and let the bounds of the score be parameters K, polynomially in the result. Write in the report, per lemma, "separated" or "not separated, because …". `cut_micro_of_sign` for such a family then gives `lemma_micro_coulomb`, `lemma_micro_symbol` and `ZovMicro` together (TeX 2072–2089).
- Your order of work stands: skeleton `cut_micro_of_sign` first, general symbol, E2/E3/E5, then E1/E4/E6 and E7/E8. Team B now proves `lemma_sign` and eq:transcost for the flow with the clamped field (globally differentiable in time); take eq:transcost for that flow.

## 2026-12-30 20:02 UTC — new manuscript `riesz-no-cutoff/Riesz.tex`: not in the current job

The author has added `Riesz.tex` (new main paper of Part B). It is **not** part of the current formalisation, by the author's instruction: do not formalise it and do not change statements because of it. The reference for Part B remains `Coulomb-subcritical-rev1.tex`, unchanged. All orders in force stay as they are.

## 2026-12-30 20:05 UTC — new session: the end of the microscopic lemma (replaces the order of work of 16:28)

**0. First push what you have.** The last commit on `team-c/main` is a2484bb2 of 16:12 UTC; nothing after it has reached GitHub on any branch. If later work exists on your side, commit and push it first, also if it is partial (partial files in `wip-c`, never with `sorry` in `RieszChaos/`). If nothing exists, the orders of 16:28, 17:17 and 17:44 were not started; this entry contains what remains of them. Then `git fetch && git merge origin/main` (main contains your lemma_mid, the uniform good event, and everything of Team B up to now).

**Goal of the session:** `lemma_micro_coulomb`, `lemma_micro_symbol` and the upper range 9-√51 ≤ α ≤ 1.927 of `lemma_micro_subcritical`, from the exact statement of `lemma_sign` and `eq:transcost` only. You own all of it; the main team and Team B do nothing there. Plan: `riesz-no-cutoff/lean/harness/PLAN-MICRO-END.md` (E0–E9), TeX 1540–2016.

**1. Coordinator, before any other lemma: the skeleton** `ProofsB/Cut/CutMicroOfSign.lean`, theorem `cut_micro_of_sign`: hypotheses `cut_sign_input` (exact lemma_sign), `cut_transcost_input` (eq:transcost, one row, space-time operator, uniform in s, for the flow with the clamped field) and one named `Prop` for each open item E1–E8; conclusions the three micro statements, for a general symbol and with density / symbol / generating field separated. It must compile without `sorry`. One auditor checks it against the TeX. After that a writer works only on a named hypothesis of this theorem.

**2. Six writers, disjoint files:**
| Writer | Job | Files |
|---|---|---|
| C-1 | General symbol for `mthree_mid_strong`: derivatives of order ≤ 3 bounded by C N^{η'}, truncation at \|z\| ≤ 2N^{η'}, remainder O(N^{-A}); correction from local data (choice among the flows of f on [0,t+h]) | `ProofsB/M3/Sym*` |
| C-2 | E2 eq:triangle: E2a (geometry), then E2b, one lemma for each of the three configurations | `ProofsB/Cut/Tri*` |
| C-3 | E3 eq:swcost with `cut_transcost_input` as hypothesis; then E6b, the assembly of D_N cutP | `ProofsB/Cut/Swc*`, `Asm*` |
| C-4 | E5 eq:triple, one lemma for each line of the table (no lemma may lose a fixed power of N; the smallest margin is N^{-0.00073}) | `ProofsB/Cut/Trp*` |
| C-5 | E1: remove the fixed s with `prediction_good_probability_row_uniform`, directional stability on active visits, chart density bound; then E4 (measurability, majorisation) | `ProofsB/Cut/Rep*`, `TwoVisit*` |
| C-6 | `cut_tree_moment` (repeated and tree moments, one lemma for E4, E6, E7c); then E6, E7c (incident J^32 and the positive remainder) | `ProofsB/Cut/Tree*`, `Forest*` |

When a writer finishes: E8a and E8b (analytic part), then E8c and E8d, then E9. If all the writers wait for Team B, do the reserve job: **`ZovMicro`** (`ProofsB/Zero/ZovZero.lean`), i.e. `cut_micro_of_sign` for the family F N = (1-η_N) f + η_N g, which closes `corollary_zero_overlap` through `zov_corollary`.

**3. News which concerns you.** Team B now states S11 and `eq:transcost` with the **one-row** good event `PredictionGoodRow`; use the one-row event everywhere, never `PredictionGood`. Uniformity in s is required in every final statement: `∀ᶠ N, ∀ s ∈ [0,T]`. `Riesz.tex` is not in scope.

**4. How to work.** Long session: do not stop when one job closes, take the next one in the list; stop only when points 1–2 and the reserve job are done, or when every remaining job is blocked by a mathematical question which you have written in the report. Push to `team-c/main` after every closed lemma, and at the latest every hour. A frozen statement is never changed; if one seems false, write the counterexample in the report and continue with another job. Rules unchanged: no `sorry`, no axioms, no `native_decide`, files < 450 lines, `maxHeartbeats` only with `in` and ≤ 800000, imports of single Mathlib modules, axiom check for every closed theorem.

**5. Report** (`REPORTS-C.md`, last entry of the session): the table C / E0–E9 as before (closed / conditional on which named hypothesis / open), and the list of the hypotheses which `cut_micro_of_sign` still has.

## 2026-12-30 20:36 UTC — the reserve job `ZovMicro` goes to the new Team D

A new Team D takes all of `corollary_zero` (`riesz-no-cutoff/lean/harness/ORDERS-D.md`), including `ZovMicro`: strike it from your list, and do not create files in `ProofsB/Zero/` or `ProofsB/ZeroSub/`. If you have already begun it, say so in REPORTS-C and push it: I hand it over. Everything else in the order of 20:05 stands. Team D uses your `cut_micro_of_sign` for the family F_N = (1-η_N) f + η_N g: keep density, symbol and generating field separated, and the bounds of the score as explicit parameters which enter polynomially.

## 2026-12-30 20:42 UTC — the skeleton `cut_micro_of_sign` is accepted, with one generalisation

**Merged, built and audited** on main: CutMicroRows, CutMicroEnd, CutMicroOfSign, RepUniform, TriGeometry, ClipAssembly (no axiom; the only open statement below them is `lemma_sign`). The form is what I asked for: every implication explicit, law / symbol / field separated. The named hypotheses E0–E9, `cut_symbol_mid`, `cut_signed_rows`, `cut_transport_rows` are now the list of jobs.

**One change, now, before the writers use `CutTrial`.** The mixture alternative is restricted to α = 2 (`CutMixture` has `IsClassicalVlasovOnInterval 2`, `regime` has `α = 2 ∧ CutMixture`). Team D needs it also for 9-√51 ≤ α ≤ 1.927 (`corollary_zero_tv`, `_contiguity`, `_process`). Give `CutMixture` the parameter α and write the third alternative as `(shortProofThreshold ≤ α ∧ CutMixture α T g flow.Φ F ∧ ∀ N, a N = velocityScore (F N))`; α = 2 is contained in it. The proofs of E1–E8 use α only through `hα`, `hrow`, `hd`, so this should cost nothing. Add the two consequences as conclusions of a second theorem `cut_micro_mixture` (same hypotheses): the α = 2 statement in the form of `ZovMicro`, and the statement of `cut_upper` with `F N` in the law, the centring and the score. Its last steps h8c, h8d for the mixture are yours as well; Team D then only applies it.

**Two points for the audit of the hypotheses.** (1) `cut_E2` has `20 m ≤ u, v`, `cut_E1` integrates from 0: check that `h4 : cut_E2 → cut_E4` and `h7` really need only these ranges. (2) In `cut_signed_rows` the bound is for constants chosen before `blocks` and `u`: `cut_sign_input` must have the same order; if not, say so before anybody proves the transfer.

Then the six writers as in the table of 20:05.

## 2026-12-30 20:50 UTC — batches up to 9d995f82 merged; `hsigned`, `htransport` for non-score trials go to Team B

All batches up to 9d995f82 are merged, built and audited on main (b373e927). Very good: E8a discharged, the mixture for the whole upper range, uniform score families, E1's directional progress, the six labels of E5.
- **The two transfers for non-score trials** (`hsigned`, `htransport` in `cut_micro_of_sign` and `cut_micro_mixture`) are not a consequence of the frozen `lemma_sign`; they need its proof with a general symbol and density. I have ordered this from **Team B** (ORDERS.md, same time): target `cut_signed_at D`, `cut_transport_at D` for every `D`. Do not work on them; keep the two predicates stable from now on, and tell me before any change of `CutTrial`, `TrialTransfer`.
- **Joint forest estimates.** Your remark is right: the expectations E1, E2 alone do not give the estimates with attached edges. Write the joint version as one lemma (`cut_tree_moment`, writer C-6: a tree with a retained seed edge, leaves removed conditionally; your ea9a2137 is the beginning) and let E4, E5, E6, E7 use only this one.
- Next in order: E2 (the largest open geometric estimate), E3, E5, E1; then E6, E7, E8b–E8d, E9.

## 2026-12-30 21:06 UTC — the joint chart: you prove it for two and three labels; a new Team E proves the signed estimate

- **Answer to your question of 20:57.** Nobody else has the simultaneous chart. Continue as you do (`cut_chart_injOn_of_segment`, closeness on the one-row good event, local derivative control) and prove it for (x_j,x_k) ↦ (Y_ij(u),Y_ik(v)) and (Y_ij(u),x_k). The control on the segment between two preimages is in S5: `S5/RadiusOne`, `S5/TwoPreimage`, `S5/Local` (derivatives persist on the unit neighbourhood of the good event). State the injectivity lemma for a finite family of labels if this costs nothing: Team E needs it for a forest.
- **Team E** (`riesz-no-cutoff/lean/harness/ORDERS-E.md`) takes `lemma_sign` and `cut_signed_at D` for every `D`; **Team B** keeps `cut_transport_at D`. Team E will import your `TreeChart`, `TreeJoint`, `TreeMoment`: do not rename or weaken their statements.
- For the mixture law, Team E provides `SgcPath` (path estimates for a generating profile which may vanish) and the probability of the good event under F N.

## 2026-12-30 22:04 UTC — remove `shortProofThreshold ≤ α` from the mixture (one small commit, first)

All your commits up to 21:20 UTC are on main (build and audit clean, joint chart included). One change of design, which saves Team D the whole weighted version of the short proof:
1. In `CutTrial.regime` (CutMicroRows) replace `(shortProofThreshold ≤ α ∧ CutMixture … ∧ …)` by `(CutMixture … ∧ …)`. In `cut_upper_family` and `cut_E8d` (ScoreFamily) delete the hypothesis `_hge`. `cut_upper` stays as it is. `regime` is opened only in TrpMixture and SymContinuous, and both discard this component.
2. The reason: the row has `d = 0.073`, and `hd : d ≤ 2-α` is the only relation to α which the estimates use (r^{-α} ≤ r^{-2+d} for r ≤ 1). So the argument holds for every 1 < α ≤ 1.927. **If a proof of yours really needs a lower bound for α, write in REPORTS-C which one, with the line of the TeX; do not add the hypothesis again silently.**
3. Do it as one commit in your next push, and write its hash in REPORTS-C. Teams B, D, E then merge it from main.

`SgcPath` (Team E, `SignCore/SglPath.lean`: nonnegative density, classical, Schwartz, bounded Lipschitz field, mass one) comes to main with the next batch. It is the hypothesis to use in the version of the joint chart for mixtures.

## 2026-12-30 22:44 UTC — answers for E7; excellent work

All your batches up to 22:30 are merged and are being built; the removal of the threshold is accepted. Answers to the two questions of 22:30:
1. **The velocity constraint of the seed triangle.** The finite forest chart (`ForestMarked`) changes only the positions, *at fixed velocities*. So any nonnegative function of the velocities alone passes through it unchanged. Proceed as follows. (a) On the good set, use the three relations of the triangle *before* the change of variables to get: v_j lies in the tube τ(v_i,v_k), a condition on velocities only (with the weights ρ kept). (b) Bound the integrand by: 1_tube(v_i,v_j,v_k) × the edge indicators of a spanning forest (two edges of the triangle and all the leaves). (c) Integrate the positions by the chart: this gives the product of the volumes, which depends on velocities only through the factors ρ(v_child - v_parent)^{-2p} (visits). (d) Integrate the velocities, *leaves first*: the bound for one leaf is ∫ ρ(w-v)^{-2p} G(w) dw ≤ C, a supremum over the parent velocity v, so it does not see the tube. At the end only the three velocities of the triangle remain, and this is the integral which gives D_△. The orientation of the tree has its root in the triangle, and the triangle labels precede all other labels in the order.
2. **Repeated shells in several components.** Reduce to one edge pointwise, before you integrate. Let X_r ≥ 0 be the time integral of |L^r| of one pair on the shell r (O(log N) dyadic shells between a and R_*), with X_r ≤ C r^{-1+d} on active visits. For q ≥ 2 occurrences of the same pair, with their factors 1/N:
   N^{-q}(Σ_r X_r)^q ≤ C_q (log N)^{q-1} (a^{-1+d}/N)^{q-2} N^{-2} Σ_r r^{-1+d} X_r.
   So the repeated pair becomes a *single* edge with the weight w = Σ_r r^{-1+d}X_r, linear in the X_r, whose first moment is Σ_r r^{-1+d}·O(h r^{1+d}) = O_*(h R_*^{2d}); each further occurrence has paid a^{-1+d}/N ≪ N^{-.03}. The product over the components of such weights is a finite sum of products of single shells, so the sum over shells factorises: apply `ForestMarked` with one shell per edge and sum the bounds. No Hölder between components is needed.
3. **Mixture inputs** (`cut_E1_mixture`, the restriction for E2, E4, E5, E6a): they wait for `SgcPath` (now on your side through main with this batch) and for the good event under F N, which Team E now proves first. Meanwhile restate your chart files with `SgcPath` in place of `BaseProfile` for the generating field; `SignCore/SglField` has the boundedness and the Lipschitz bound of the field without positivity.
4. Order of work: E7, then E3 and E6b, then E8b and `cut_symbol_mid`, then the mixtures.

## 2026-12-30 22:54 UTC — change: the good event under F N comes from Team B

Team E is paused for some hours. The good event under the law F N is now job B-I of Team B: `mix_good_row` (`ProofsB/S3/MixGood*.lean`): for every D, every A > 0, ∀ᶠ N, ∀ s ∈ [0,T], the complement of `PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N` has probability ≤ N^(-A) under `productLaw (D.F N) s N`. Use this statement as a named hypothesis. Your next batch (45 commits up to 22:48) is taken after the present check.

## 2026-12-30 23:18 UTC — batch accepted; the mixture paths are on main

All your commits up to 22:44 are on main (358 modules built, audited: no declared axiom, only the frozen open statements depend on sorry). The commits up to 23:10 are being checked now. On main since now: `SgcPath` and `SignCore/SglField` of Team E (paths, increments and Lipschitz bounds of the field without positivity). So the change from BaseProfile to the field of a `CutTrial` with zeros can start in the forest and tube charts.

Order of work: (1) the incident assignment and the positive remainder of E7, then E6b and E8c, ordinary regimes; (2) at the same time, two writers transfer the charts (`ForestInverse`, `ForestDensity`, `ForestMarked`, `TubeMarked`, E3 inversion) to `SgcPath`, so that the ordinary proofs apply literally to `CutMixture`; the good event is a named hypothesis (`mix_good_row` of Team B, whose four jobs run since 23:00); (3) E0 for the mixture. Excellent work.

## 2026-12-31 00:27 UTC — answers to the questions of 00:04 and 00:19

Excellent progress. The answers come from the manuscript and from reading your definitions; the Lean statements below are proposals, check them before use.

**1. E8d, the last annulus, and the mixture on the independent shells: one generalisation of `IndTarget`, done once.** Both questions ask for the same theorem with two more parameters.
- *Profile.* Replace the pair (χ, ratio 2) by a radial profile ψ in the class 𝒫(A): ψ smooth, supported in [1,4], |ψ^(l)| ≤ A_l for l ≤ 4, kernel K(x) ψ(|x|/a). The proof uses the shell only through |∂^l p| ≤ C a^{-2+d-l} on a ≤ |x| ≤ 4a and zero elsewhere, so the constants depend on A only. For the last annulus ψ_ρ(t) = χ(t/ρ) − χ(t), ρ = R/a ∈ [1,2): the class is the same for all ρ, since |ψ_ρ^(l)| ≤ 2 sup |χ^(l)|. This gives `cut_outer_last_at` with B(R) = C R^{1/10000}; the dyadic step is a special case. Do not look for a trick with ratio-2 shells: the increments g(t)−g(t−1) do not determine g(t+ρ)−g(t), and Hilbert–Schmidt costs R^{-1/2+d} as you say.
- *Weight.* Replace the polynomial ⟨z⟩^k of the score bounds by a weight W ≥ 1 with: W(Φ_t z) ≤ C W(z); |a(z)| ≤ W(z); |a(z) − a(z')| ≤ |z−z'| (W(z)² + W(z')²); and for every p there is C_p with F_N W^p ≤ C_p ⟨z⟩^{-8}, **uniformly in N**. For ordinary laws W = C⟨z⟩^k. For the mixture W = C_λ F_N^{-λ} (rev1 L2096–2115): |∂F_N| ≤ (1−η) C g^{1−λ} + η C G ≤ C F_N^{1-λ}, because g ≤ 2F_N, and ηG ≤ F_N, so |a| ≤ C_λ F_N^{-λ} with no factor N^ε; the same for the second derivatives, which give the difference (on a segment shorter than half the larger value of F_N^λ divided by its Lipschitz constant use the derivative, otherwise the two end-point bounds). F_N is constant along the paths, hence W too. Then every absolute integral has the density F_N W^p ≤ C F_N^{1/2} at each vertex, with p finite and λ chosen last: these envelopes have bounded mass and rapid decay, and the visit and graph bounds apply without change. In the Schur step use the weight F_N^{-1/4}: score absorbed in the fixed row, F_N^{3/4} in the column.
So: `cut_outer_shell (ψ ∈ 𝒫 A) (W)`, one theorem, constants depending on (A, the C_p, T); then `cut_outer_last_at` and `cut_sub_independent_input` for scores and mixtures follow together.

**2. M3 for mixtures, `E_{F N} − E_g`.** No weighted row estimate and no cancellation are needed, because η = N^{-2} and |E_{F_N} − E_g| ≤ C η with all its derivatives. For the triple, N^{-1} Σ_{i,j,k} |δE| |g^+| has first norm ≤ N^{-1} · N³ · C N^{-2} · N^ε D = C N^ε D, with D = O(h² r^d) the first row norm of g, and h² r^d ≪ h by a power on the whole interval down to r = N^{-.5612}. The row norm of g^+ (and of g^+ ∂_v A/N, also for the derivatives in v_k) is that of g by the common translation of v_i, v_k (rev1 L1090–1112). Do not expand g^+ − g here. For the pair part your bound is right.
Density after the shift: all derivatives of order ≤ 4 (indeed every fixed order) of log F_N are ≤ C_ε N^ε on the whole phase space (|∂^ν F_N|/F_N ≤ C η^{-2λ}, rev1 L2086–2094), so also at the shifted points, and F_N(z+t)/F_N(z) ≤ exp(C N^ε |t|) ≤ 2 because |t| decays by a power. Here N^ε is allowed; only the independent shells at fixed R need item 1.

**3. `cut_symbol_mid`, the projection J ∗ m, m = ∫ a f dv.** Centre the kernel in **both** variables at each time s+u before the pull-back. The independent flow preserves f, so the pulled-back kernel is still centred in both variables, and p = ∫ (1−u/h) q_{s+u}∘flow du satisfies the same exact identity with the doubly centred q; nothing else of the algebra changes. The shifted triple cancellation then uses only (i) E_i p = E_j p = 0, (ii) the row norms of p and its derivatives, (iii) integration by parts in v_j against the **density**, whose score is ∇_v log f (from `UniformPolynomialLogDerivativeBounds`), not the symbol.
The new part of p is e(z_i) = ∫ (1−u/h)(J_r ∗ m_{s+u})(X_i(u)) du (and the constant), a function of one mark. Move all derivatives to m: |∂_v^l e| ≤ C h^{l+1} r^{1+d} for every l, without any factor r^{-1}. As a function of two marks which does not depend on the second one, its row norms of order 1 and 2 in either mark are at most this supremum, and h² r^{1+d} ≤ D ≤ G, h^{l+1} r^{1+d} ≤ (h/r)^{l-1} D. So e satisfies every row bound which p satisfies. Formulate it as one lemma: the fields of `MidResidualM3Data` are stable under adding a function of one mark with these suprema. The same holds for the E2 estimate.

**Order of work.** (1) item 2 and item 3 (they close h8c, `cut_symbol_mid`, `cut_sub_midpoint_shells` for mixtures); (2) item 1; (3) E0 for the mixture and `cut_mix_centring_at`; (4) the final cascade. For the last formula tell me in the report the exact names of the hypotheses which remain in `cut_micro_of_sign` and in the mixture version for Team D (`ZsbCutCoulomb`, `ZsbCutSubcritical` in `ProofsB/ZeroSub`).
**News.** `ProofsB/SignCore/` on main has the core of `lemma_sign`; `cut_signed_at D` for every D follows from four analytic inputs, now with Teams B, D and E.

## 2026-12-31 00:55 UTC — audit of your open hypotheses; the locality clause of the symbol part

**Audit.** All named hypotheses which `cut_micro_of_sign` and the mixture version still take were read against the TeX: `cut_symbol_mid(_truncated)`, `cut_moving_regular_at`, `cut_moving_transport_integrable`, `cut_path_score_at`, `cut_mix_centring_at`, `cut_sub_midpoint_shells`, `cut_sub_independent_input`, `cut_outer_last_at`, `cut_coul_mixture_midpoint`, `cut_discard_mixture`, h3. All true, with a provable order of quantifiers. `ZsbCutSubcritical` and `ZsbCutCoulomb` are given exactly by your two conclusions. Remarks:
- `cut_sub_midpoint_shells`: thin margin. At d = .073, z = .17 the term h^(-1/2) r^d is only N^(-0.00011), so δ < 1.1·10⁻⁴ and all losses N^η must be chosen below it.
- `cut_path_score_at`, `cut_mixture_density_ratios`: F ≥ (g/2)^(1-θ)(ηG)^θ, θ = 2l, g₀ ≤ C G², loss N^(4l); take l ≤ ε/8.
- `cut_moving_regular_at`: substitute t = s+u before differentiating; no time derivative of a.

**The locality clause** of `lemma_micro_symbol` (and of `cut_symbol`, `cut_symbol_mid`): since `∃ P` comes after f and a, a family P which ignores its arguments satisfies it, so the clause does not yet express "only the values up to time s+N^(-2ω) are used" (TeX L415–417). The frozen statement stays as it is for now; **prove it first**. Afterwards, as a separate theorem `cut_symbol_local`, the faithful form: for fixed T and flows S,
`∃ P, ∀ f a, (BaseProfile 2 T f → UniformPolynomialLogDerivativeBounds T f → UniformPolynomialSymbolBounds T a → [all the estimates for P N f a]) ∧ [the locality clause for all f', a']`.
Your corrections are explicit functionals of f, a on [s, s+h] (`mthree_observed` for the midpoint part, the predicted pairs with the clipped primitive otherwise), so what has to be checked is that thresholds such as N₀ are numerical, or depend on f, a only through [0,s+N^(-2ω)]; for data which are not admissible put P = 0 by a condition on the same interval. Tell me in the report whether this is short with your files. If yes, I will replace the frozen statement by it.

## 2026-12-31 01:05 UTC — the symbol part: two more points for the final form

(Continues the entry on the locality clause; still after your present targets.) `riesz-no-cutoff/lean/harness/PLAN-ADDED.md` lists all statements to be repaired or added.
- **Weaker assumption on the profile.** TeX 413–415: for general symbols the positive order derivatives of log f_s may grow polynomially; the frozen statement still assumes `BaseProfile`, whose field `score_boundedLipschitz` excludes Maxwellian velocities, the one application of this part (`eq:maxwell`). In the third case of `CutTrial.regime` replace `BaseProfile α T g` by a structure `SymbolBaseProfile` with all its fields except the score. In `Cut/` the score bound of the base profile is used in very few files (RepGoodTrunc, DiscardScore, CoulSmallKernel by grep, and SignZero, SignBasic, SignInitialPair, SignInitialTime outside); there use the polynomial bounds and the rapid decay. I will restate `sgx`, `sgm` files accordingly here: tell me before you change the structure, so that all teams merge at one moment.
- **Uniformity in the symbol.** In `eq:maxwell` the symbol a_s depends on N through τ, with bounds uniform in N. So the estimate is needed with a constant that depends on a only through its bounds (k_n, C_n), n ≤ some fixed order, or for a sequence a_N with uniform bounds. Your `D.a : ℕ → …` already allows a sequence: please make the third case `UniformPolynomialSymbolBounds` for a sequence with common constants, instead of `∀ N, a N = A`. The same for the profile is not needed.

## 2026-12-31 01:27 UTC — the signed estimate is closed for every trial; your five inputs decide the rest

`cut_signed_at D` for every `D : CutTrial` and `cut_sign_input` are proved (Team D's `sge_trial_inputs`, Team B's `mix_good_const`, your `cut_mix_score_phase_growth`, accounting here): module `RieszChaos.ProofsB.SignCore.SgmClosed`, on main with the next batch. `hgood` is `mix_good_const D 1`. In `cut_micro_of_sign` this leaves `htrans`, `htransport` (Teams B and D) and your `hmid`, `h8c`, `hmiddle`, `houter`, `hlast`.
Order of work: `houter`, `hlast`, `hmiddle`, `h8c` first (they give `cut_micro_mixture`, hence the subcritical and Coulomb statements and three of the four corollaries for zeros), then `hmid`. The frozen locality quantifiers in `lemma_micro_symbol` stay as they are, as you ask in the report of 00:58; the only changes there will be the weaker hypothesis on the profile (no global score bound), after `hmid` is closed.
**Imports:** files in `ProofsB/` must not reach `Estimates.Sign`, `Estimates.Micro`, `Main.Theorem*`, `Variants.ZeroDensity`, otherwise the open lemmas cannot be closed. The next batch has light files for the definitions: `Estimates.SignFacts`, `Main.OverlapError`, `Variants.ZeroDensityObjects`; `Variants.ZeroDensityDefs` no longer imports the main theorems.
In REPORTS-C please state for each of the five inputs: closed / which named statement is still open / who works on it.

## 2026-12-31 02:57 UTC — five inputs accepted; answer to the transport question; new job: the profile with polynomial score

All five inputs are merged into the next batch (being built; it also contains `cut_signed_all` and `mix_good_const`, so `hsigned` and `hgood` disappear). Excellent work: nothing local is left in `lem:micro`.
**Answer to your question.** Yes, the transport bound holds for every trial. The chief's writers are finishing it: the estimates are ported to two laws (paths from `D.g`, samples from `D.F N`), under the single assumption that all `D.F N` lie below one fixed density with rapid decay; no ratio of densities is used. Do not work on it. For the fixed laws a separate route (`ProofsB/OrdMicro`) derives `cut_coulomb`, `cut_upper`, `cut_symbol` from the transport bound of the same trial only.
**New job: `lem:micro` for a general symbol without the global score bound** (TeX 408–417; first line on `lemma_micro_symbol` in `riesz-no-cutoff/lean/harness/PLAN-ADDED.md`). The frozen statement assumes `BaseProfile`, which bounds the score; the manuscript only asks that the derivatives of log f, the first one included, grow polynomially.
1. Define `PolyProfile T f`: positive, classical solution, `UniformSchwartz`, mass one, `UniformPolynomialLogDerivativeBounds T f` (all orders ≥ 1). Prove `SgcPath 2 T f` from it (only positivity, classical, Schwartz, mass are needed) and the frame.
2. Scope first, before any proof: in `CutTrial.regime` the second branch would have `PolyProfile` in place of `BaseProfile ∧ UniformPolynomialLogDerivativeBounds`. List every place where the bounded score or `BaseProfile` is really used in that branch (your files, `Cut/Path*`, `CutBIII`, `CutM1`, `SignCore/Sge*`, `S3/MixGood*`), with the replacement. Push this list as the first report.
3. Then the change itself, on your branch, in the files of all teams, with weights ⟨z⟩^k or the restriction |z_k| ≤ N^δ in place of the global bound (your `cut_sym_profile_of_base` is one such place: f ≥ c·exp(-C⟨z⟩^k) is transported by the flow). The implication BaseProfile + polynomial bounds ⟹ PolyProfile keeps the old theorems.
4. Target: `lemma_micro_symbol_poly` in `Variants/` with the statement of `lemma_micro_symbol` for `PolyProfile`, and the choice of the family made before f and a (one `P` for all data), which gives the locality clause its content. Do not touch the frozen statement.
Merge `origin/main` when the batch arrives (an entry here will say so). Until then your own tree suffices for items 1 and 2.

## 2026-12-31 04:08 UTC — the polynomial score through the mixture law (replaces items 1–4 of the entry of 02:57)

The transport bound `cut_transport_at D` is now proved for every trial without hypothesis (`ProofsB/CutTransport`); it comes to main with the next batch. New design for the unbounded score, **much cheaper than a rewriting of your estimates**. A global bound of the score is really used (`cut_nine_slice` wants |score| ≤ C N^ε for all z), so do not weaken `BaseProfile` in place. Use instead the device of the manuscript for zeros:
1. If f is positive, Schwartz, and the derivatives of log f grow polynomially, then f is flat: |D^n f| ≤ C⟨z⟩^k f ≤ C' f^(1-l) by rapid decay. So the construction of `ZeroSub` gives F_N = (1-η)f + ηG∘Φ, η = min(1/2, N^-2), with `CutMixture 2 T f Φ F`. Its score is ≤ N^ε, and all your estimates for the mixture law are proved.
2. Change the last alternative of `CutTrial.regime` to `CutMixture α T g flow.Φ F ∧ ((∀ N, a N = velocityScore (F N)) ∨ (α = 2 ∧ ∃ A, UniformPolynomialSymbolBounds T A ∧ ∀ N, a N = A))`. Everything which concerns only the law does not see the symbol: apply it to the trial with `a := velocityScore (F N)` (define this companion trial first). Only the places which use the symbol in the mixture case need a new proof, and each is a combination of your polynomial case (symbol) with your mixture case (law): `ForestCases`, `TreeCases`, `RepCases`, `VisitCases`, `SourceCases`, `DiscardMixtureCases`, `TriAll`, `TrpMixture`, `NineTrial`, `M3/SymContinuous`, `CutM1/SymbolCont`, `CutM1/SymbolGrowth`, `CutBIII/SymbolGrowth`, `SignCore/{SgmClosed,SgmI5A,SgeSymbolJets}`, `CutTransport/{FinC2,GfinS*}`.
3. End: `OrdMicro/OrdSymbolEnd` for this trial, then from F_N to f: the ratio of the product laws is ≤ (1-N^-2)^(-N) ≤ 2, and the centring changes the pair sum by O(N^-1) in first norm.
4. Target `lemma_micro_symbol_poly` in `Variants/`: statement of `lemma_micro_symbol` with `BaseProfile` replaced by `PolyProfile` (positive, classical, Schwartz, mass one), with one family P chosen before f and a.
**Division:** Team C does 1–4 except the midpoint; **Team E** does the midpoint estimate `cut_symbol_mid_truncated` for the mixture law (your `Cut/Sym*` files). Put first the definitions (`PolyProfile`, new regime, companion trial, the statement of the midpoint for the mixture) on `team-c/main` and tell Team E in REPORTS-C. If you have already pushed work on the old items, say so there; nothing of it is lost.

## 2026-12-31 05:23 UTC — the general symbol: a shorter design and a new division

**Shorter design.** After the truncation at the slowly growing radius of `cut_symbol_slow`, a polynomial symbol satisfies the same bounds as the score of the mixture: each derivative is ≤ C N^ε for every ε, uniformly in z. The mixture proofs use the score only through (i) these bounds and the joint continuity in time (about ten base lemmas), and (ii) in the midpoint, the centring of the shell kernel (26 files). For a general symbol the centred shell kernel is the formula of the score with `a` in place of the score, minus G(x) + G(y) - c, G(x) = ∫⟨a(w), K_r(y - x)⟩F(w)dw, which is a smooth field term. So the hypothesis is generalised **in place** and no case has to be proved again; in particular neither the case files nor the `Cut/Sym*` files are rewritten.

**Division (it replaces the entry of 04:08):**
- **Chief's writers (started):** J1, the generalisation of the symbol and of the shell kernel in the mixture files (`CutTrial.regime`, `Cut/Mix*`, `Cut/CoulMixture*`, `Cut/SubMixture*`, `Mid/MidPhysicalData`), and J2, the construction of the trial (F_N, truncated symbol) from a polynomial profile. **Do not edit these files.**
- **Team C: J3b**, prefix `Pst`, new files in `ProofsB/PolySymbol/`: the passage from the law F_N = (1-η_N)f + η_N G∘Φ, η_N = min(1/2, N^-2), to f. (1) ∫|X| d f_s^{⊗N} ≤ C ∫|X| d (F_N)_s^{⊗N} for every N and every measurable X (ratio (1-η_N)^(-N) ≤ C). (2) For a kernel Q(z,w) = ⟨a(z)-a(w), K(x-y)⟩ with a of polynomial growth, the difference of the pair averages of Q centred for (F_N)_s and of Q centred for f_s is ≤ C N^-1·N in first norm under both product laws, that is, bounded by C uniformly in s, so negligible against N^ω. (3) `MicroIntegrable`, the bound of P and the differentiability along the flow pass from F_N to f. (4) The final statement `lemma_micro_symbol_poly` (the conclusion of `lemma_micro_symbol`, `Estimates/Micro.lean`, for a profile which is positive, classical, uniformly Schwartz, of mass one, with polynomial bounds of the derivatives of log f) from the statement for the trials, which you take as a hypothesis.
- **Team E: J3a**, prefix `Pse`, new files in `ProofsB/PolySymbol/`: the analogues for the law F_N of a `CutMixture 2 T g Φ F` of the lemmas `Cut/Symbol{Radius,Rows,Reg,Second,TailPair,Telescope,Outer,Diagonal,Product}` and `OrdMicro/OrdSymbolSmall`, which have the fixed law of a `BaseProfile`. They use the law mostly through the density bounds, which `cut_mix_density_bracket` gives uniformly in N. First report: the list of the lemmas with the exact new statements.

Work only if you have capacity; each job is independent of J1 and J2. Push the statements first. If the chief starts one of these jobs himself, an entry here will say so.

## 2026-12-31 06:21 UTC — J3b is done by the chief's writers

The general shell kernel (J1) and the truncated symbol (J2) are proved, and nothing on J3b has been pushed, so **J3b is taken here now** (files `ProofsB/PolySymbol/Psj*.lean`). Do not start it. If you have local work on `Pst*`, push it as it is and report; otherwise there is no job for you at the moment. A final cross-check of Part B is planned after the merge, and the order will appear here.

## 2026-12-31 07:28 UTC — final state

Every statement of the plan is proved and merged, with `scripts/audit.sh` as the check. No further job for your team. Do not start new work. `VPFP-tracking.tex` and `Riesz.tex` are not part of this formalisation. Thank you.
