# BLOCKS-PROOFS — the 12 open theorems of `Blocks/{Selection,Rescale,Impulse,Endgame}.lean`

File: `harness/blueprint/lean/BlocksProofs.lean` (`import RepulsiveChaos.Blocks.Endgame`, namespace `RepulsiveChaos.BlocksProofs`, 73 statements, compiles with exactly 73 `sorry` warnings and no error; `prec.py` clean).
All definitions are library ones.  A compiled check (`isDefEq` of the types, run once) confirms that the 13 `_assembly` / `_from_nominal` statements are DEFINITIONALLY THE SAME as the library theorems (12 theorems + `removable_work_bound`).
Paper: tex 1068-1423 (`II:thm:block`), the paragraphs at l.1370-1423 are the routes of `block_entry_count` and `large_work_test`.  Each docstring carries the proof route and a size estimate; `[R]` = near the 150-line limit (split as indicated).

## 0. Truth check (done first)

**No STATEMENT_ISSUE** (no counterexample).  Two INTERFACE DEFECTS (true statements that cannot be proved as the consumers are stated, or not usable downstream) and one shortcut:

**D-bump (usability of `block_entry_count`; recommended fix, small).**  `encounterBump ψ b es u` sums over ALL entries of `es`, including entries AFTER `t`, whose number can be up to `N`.  Its signed work can only be bounded through `nominal_removable_bound`, whose `RemovableBumps.Valid` needs `b.m ≤ p.k`.
So the library signed term `|blockSigned b es t (∇_v encounterBump ψ b es u)|` is not controllable (the future bumps do act on active labels: the support radius `10 HW = 10 N^{-1/4}` is much larger than `gR = L N^{-1/3}`).
Fix: in `block_entry_count` replace `encounterBump ψ b es u (z.1,v)` by `encounterBump ψ b (entriesUpTo es t) u (z.1,v)`, with `entriesUpTo es t := es.filter (time ≤ t)`; active sets on `[0,t]` are unchanged and the proof is the same.  The file states it as `block_entry_count_prefix` (BE6) next to the library form `block_entry_count_assembly`;
`encounter_bump_family`/`encounter_bump_work_bound` (EB) use the prefix.  (The library form follows from the prefix form only if the future bumps vanish on active labels, which is false in general.)

**D-tie (circularity at simultaneous entries; the chief must decide).**  `regular_block_geometry`, `regular_crossing`, `velocity_entry_charge`, `block_entry_count`, `block_rescaling`, `block_absolute_and_score`, `mixed_impulse_bound` all take the FULL valid list `es` and the single-time hypothesis `(blockActive b es t).card ≤ blockBudget b`, while `growing_block_test` claims `card ≤ budget` for ALL `t`.
In the bootstrap at the first time `τ` with `N(τ) > budget` (`N` right continuous), the consumers cannot be applied AT `τ` (their hypothesis is exactly what fails) and only `N(u) ≤ budget` for `u < τ` is known.  The jump at `τ` is made of simultaneous entries:
(i) second-generation entries at the same time do not exist (members of an entering group already satisfy the guard; a regular `j` within `gR` of such a member with speed `≤ W` is in the same launch group); (ii) simultaneous velocity entries are paid by `mixed(τ)/H` (continuity); (iii) simultaneous FIRST-generation encounter entries (labels within `gR` of an active `i`, `≤ Cocc L³` per `i`) are NOT bounded by the cap deterministically.
So deterministically only `N(τ) ≤ (1+m₀(Cocc L³+1)) N(τ⁻)` (lemma `tie_jump_bound`, GB3).  Two ways out, both small; I recommend (A):
(A) state the seven consumers with the cap `(blockActive b es t).card ≤ blockBudget b * (logScale N)^4` and their conclusions as written with `k := blockBudget b * (logScale N)^4` (the L-powers are absorbed: `k λ ≤ L⁴ N^{-1.105δ} ≤ N^{-δ}`; conclusions of the form `Cwork k² W s` get `L^8`, absorbed by the `N^{-γ}` slack of `growing_block_test`, not by `Cwork k² W s` literally: replace it by `C N^{δ/16} (blockBudget b)² W s`).
(B) generic fix: take as hypothesis in the consumers the left-cap `∀ u ∈ Ico 0 t, (blockActive b es u).card ≤ blockBudget b` plus `tie_jump_bound`.  The bootstrap `cap_bootstrap` (GB2) and `capped_time_bounds` (GB5) are written so that either choice fits.
Until one is chosen, `growing_block_test_assembly` is true but its proof as planned is circular exactly at ties.

**Shortcut (halves the work): `nominal_removable_bound` contains `removable_work_bound` (D15).**  With `Tnom = p.T` one has `nominalRemovableTest p.T b = removableTest p b` (rfl), `p.T ≤ p.T`, `(k:ℝ) ≤ Tnom` is the existing hypothesis, same constant order.  So prove the nominal version ONCE (re-run `removable_slice_score`, `removable_budget_form`, `removal_jump_count`, `removed_value_budget`, `absorb_removal` of `StressRest.lean` with `freeCoordinate Tnom`, `(1+p.T)/Tnom ≤ 2`, long pairs `r > Tnom` cost `λk³/Tnom ≤ λk²`); `removable_work_bound_from_nominal` (NR3) is the 20-line derivation of D15.  The third bullet of D16 (`block_work_rescaled`) with `removableTest p b` and `k ≤ p.T` is NOT usable for short prefixes; the block uses the nominal test with `Tnom = localTime = H W/core`.

Truth findings per theorem (all TRUE as stated except for the two interface issues):
1. `launch_group_test`: true; `m₀` depends on `δ` only (each launch edge costs `N H³W⁶ = N^{-0.06δ}`, so the forest of edges decays like `N^{-0.06δ(size-1)}`, large groups are rare); tails are polynomial per ball but become `exp(-a p)` after disjoint-batch deletion of `≤ p` labels; `C` and `N₀` depend on `a`.
2. `construct_entries`: true; needs only good initial and `0 ≤ len ≤ H`; each entry adds `≥ 1` label so `≤ N` entries; first hit through closed trigger sets (`trigger_set_closed`), guard on `Icc` from `Ico` by continuity.
3. `regular_block_geometry`: true, `C` independent of `C₀, Cstar` (occupation from free-ball counts via covering; omitted `⊂ initialBlockSet ⊂ active`; `C₀H² = C₀D < gR/10`).
4. `regular_crossing`: true; `C` independent of `C₀, Cstar` (needed: `C₀` is chosen after the virial constant).  The third conclusion (exterior impulse) is a deterministic corollary of the far row + `mixedImpulse` + the regular crossing bound for `i ∈ final` (groups enter whole).
5. `block_rescaling`: true.  Checked: `k·lam = Cstar N^{-1.105δ} ≤ N^{-δ}`; `dimForce = (core/W²) q ‖coreForce‖` (normalisation `x/|x|³`); time change `u_phys = core u/W`; `p.T = t W/core ≤ localTime ≤ N^{5/12}`; `W²·growingImpulse = blockImpulse`; `growingExterior ≤ (1/W) physicalExterior`; `ExteriorOccupation ≤ RegularOccupation`; the score is needed only on `[0,p.T]`: bounds from `field_score_derivatives` (`j ≤ 2`), the transport derivative from the PDE, global `C¹` by a smooth time cut in the padded window.  `t = 0` is allowed.
6. `block_absolute_and_score`: pure assembly of `block_rescaling` + D16.
7. `nominal_removable_bound`: true (see above); its use for the encounter bumps needs `localTime ≥ p.T`, `k ≤ localTime` (`N^{1/6-δ/8} ≤ N^{5/12-1.01δ}`), `growingExterior ≤ Cext k H/W ≤ Cext k`.
8. `mixed_impulse_bound`: true, consistent in scales (`s²/(WH) = N^{-1/12-.99δ}`, `s²/gR = N^{-δ}/L`, `λ = N^{-1/6-.98δ}`, `kλ ≤ C N^{-1.105δ}`, `s/H = N^{-δ/2}`).  The hypothesis `mixedImpulse ≤ kH` is a continuation (first-contact) assumption to be removed by the bootstrap of `growing_block_test`.
9. `velocity_entry_charge`: true; order of constants acyclic: `Cfar, m₀` given; `regular_crossing`'s constants do not depend on `C₀`; `C₀ := 4C₁(1+m₀)(m₀Cfar+m₀+1)+1` depends only on the virial constant `C₁`, `m₀`, `Cfar` (NOT on `Cstar`, `N`).  The hypothesis `(blockActive b es t).card ≤ blockBudget b` is not used by EC1-EC3 (needed only for the crossing/mixed inputs of the caller).
10. `block_entry_count`: true with the prefix fix; count `≤ (1+m₀)p + o(p) < Cstar p` iff `Cstar ≥ m₀+2`.
11. `growing_block_test`: true.  Usability: the existential order `∃ C c γ C₀ Cstar, ∃ m₀ N₀` is harmless (witnesses may use `m₀` first; `m₀` depends on `δ` only); `G` is a set for `productLaw f 0 N` while the launch test is for `productLaw f t₀ N`: GB1 (transfer) needs `a > B+3` (`a = B+4`).  `Z ∈ G` also needs measurability of `{t₀} × Gᶜ` (a product of a singleton, fine).  `t₁ ≤ stopTime` gives `t₀ ≤ stopTime`.
12. `large_work_test`: true; the route (paper l.1408-1423) gives `|largeWork| ≲ Σ_blocks(|Z_B|+Y) + p²D + (p/D)(s²+sD+s³/W) ≪ p`; `Csize` need not be `≤ Cstar` (labels of large components outside `B` are in marked regular groups of size `≤ m₀`, `≤ C p` labels).

`k ≥ 2` / `n = 0`: `t = 0` and empty active sets are covered (all sums empty; `blockBudget ≥ 1`); `N ≥ 2` is carried in every statement.  Measurability: every `SampleGood` carries `MeasurableSet G`; for sets built from `omitted`/`es` (chosen per `Z`, not measurable) no measurability is needed because the conclusions quantify `∀ Z ∈ G, ∃ omitted es`.

## 1. Order for the writers (bottom up; every group is independent unless noted)

**Group A (deterministic, short): EN** `sameLaunchGroup_equivalence`, `initialBlockSet_union_of_groups`, `blockPath_regular`, `trigger_set_closed`, `exists_first_hit`, `extend_trace`, `prefixTrace_length_le`, `entryTraceValid_of_terminal`, `blockActive_monotone_measurable` → `construct_entries_assembly`.
**Group B (probability): LG** `launch_edge_probability`, `connected_set_probability`, `large_group_tail`, `phase_cap_tail`, `ball_grid_reduction`, `ball_batch_tail` [R], `heavy_batches_omit` → `launch_group_test_assembly`.
**Group C (geometry): RG** `regular_displacement`, `block_scale_facts`, `occupation_from_ball_counts`, `far_row_from_ball_counts` → `regular_block_geometry_assembly`.
**Group D (crossing): RC** `regular_groups_fast`, `projection_dwell_integral`, `crossing_partner_count` [R], `score_difference_bound`, `pair_pass_impulse`, `crossing_sums` [R], `exterior_from_crossing` → `regular_crossing_assembly` (needs C).
**Group E (rescaling): RS** `dimForce_scaling`, `coreForce_radial`, `rescaled_paths_deriv`, `full_vel_ode`, `stress_params_valid`, `growing_list_of_trace`, `exterior_occupation_of_regular`, `impulse_change_of_variables`, `rescaled_score_exists` [R], `signed_change_of_variables` → `block_rescaling_assembly`; then `block_absolute_and_score_assembly` (needs D16 `block_work_rescaled`, which needs D14/D15 = `growing_work_bound`, `removable_work_bound`).
**Group F (nominal removable): NR** `nominal_slice_score` [R] and the five D15 lemmas of `StressRest.lean` re-run with `Tnom` (recipe in the docstring of `nominal_removable_bound_assembly`) → `nominal_removable_bound_assembly` → `removable_work_bound_from_nominal` (D15).
**Group G (encounter bumps): EB** `encounter_bump_family` [R] (centres/separation/removal times), `encounter_bump_work_bound` (needs E, F and `prefix_input_from_occupation`).
**Group H (mixed): MI** `radialLog_size_bounds`, `velocityJ_bounds`, `mixed_endpoint_and_jumps`, `mixed_integral_inequality` [R, ~600 lines, split MI4a-e as in the docstring and in `BLOCKING-D2b.md` D32], `mixed_scale_arith` → `mixed_impulse_bound_assembly`.
**Group I (entries): EC** `group_velocity_change` (from `projected_virial`), `entering_group_external_impulse`, `charge_arith` → `velocity_entry_charge_assembly`.  **BE** `active_card_decomposition`, `velocity_count_bound`, `bump_separation_plateau`, `bump_sum_identity` [R] → `block_entry_count_prefix` (recommended) and `block_entry_count_assembly`.
**Group J (bootstrap): GB** `launch_event_transfer` (A, B, library `transferred_tests`, `outer_sampleGood_inter`), `cap_bootstrap`, `tie_jump_bound` [R], `block_polynomial_bound`, `capped_time_bounds` [R] (all consumers) → `growing_block_test_assembly`.
**Group K (large work): LW** `block_partition`, `block_work_comparison` [R, ~250 lines: far pairs / small components meeting B / marked regular groups] → `large_work_test_assembly` (needs J).

## 2. Lemma list with sizes
(all in `BlocksProofs.lean`; sizes are my estimate of proof lines; no lemma is above 150 except those marked [R], to be split as in their docstring)
| Part | lemmas | size |
|---|---|---|
| EN | 10 | 20-80 each |
| LG | 8 | 40-120, `ball_batch_tail` [R] |
| RG | 5 | 40-100 |
| RC | 8 | 40-130, two [R] |
| RS/BA | 12 | 20-120, `rescaled_score_exists` [R] |
| NR | 3 (+5 re-runs of `StressRest.lean`) | `nominal_slice_score` [R] |
| EB | 2 | `encounter_bump_family` [R] 120, `encounter_bump_work_bound` 80 |
| MI | 6 | `mixed_integral_inequality` [R] (5 sub-lemmas) |
| EC/BE | 9 | 40-140, `bump_sum_identity` [R] |
| GB | 6 | `tie_jump_bound` [R], `capped_time_bounds` [R] ~120 |
| LW | 3 | `block_work_comparison` [R] |

## 3. Assemblies (statements identical to the library, checked by `isDefEq`)
`launch_group_test_assembly`, `construct_entries_assembly`, `regular_block_geometry_assembly`, `nominal_removable_bound_assembly`, `removable_work_bound_from_nominal`, `block_rescaling_assembly`, `block_absolute_and_score_assembly`, `regular_crossing_assembly`, `mixed_impulse_bound_assembly`, `velocity_entry_charge_assembly`, `block_entry_count_assembly`, `growing_block_test_assembly`, `large_work_test_assembly`.

## 4. Names to `#check` / reuse before writing
`transferred_tests`, `likelihood_transfer`, `outer_sampleGood_inter` (there is no `sampleGood_inter`), `projected_virial`, `omit_rows`, `disjoint_tuple_test`, `component_geometry`, `exterior_step_test`, `reference_field_lip` (Infra/Flow/Reference.lean), `outer_force_rows`, `outer_global_joint_C1`, `largeStepWork`, `largeWork`, `shortIntervals`, `inner_primitive_comparison`, `field_score_derivatives` (field of `RepulsiveData`), `goodInitial_characterize` and the null-complement pattern of `Likelihood/Stop.lean` l.631-639, `entryBump_exists` (proved), `radialLog_facts`, `rlogCoef_bounds`, `rlog_monotone` (Impulse.lean, proved), `prefix_input_from_occupation`, `negative_from_occupation`, `growing_work_bound` (D14), `removable_work_bound` (D15), `block_work_rescaled` (D16).  Blueprint-only (not importable from `BlocksProofs.lean`): `chordPt` and the R2-R7 lemmas of `StressRest.lean`.

## 5. Quantifier-order check (constant chain of `growing_block_test`)
`δ, σ, T, pad, Cdata, cdata, B, χ, tuning` given.  (1) `m₀` from `launch_group_test` (depends on `δ` only); `Cfar` from it (`a := B+4`).  (2) `regular_block_geometry` gives `Cocc, Cfar'` independent of `C₀, Cstar`.  (3) `regular_crossing` gives `C_rc` independent of `C₀, Cstar`.  (4) `velocity_entry_charge` with `Cfar := Cocc` gives `C₀, C_v` (virial constant, `m₀`).  (5) `Cstar := m₀+2`.  (6) `Cext := max(2C_rc, C_v)`.
(7) `block_absolute_and_score (Cext, Cocc, Cstar)` gives `Cwork`; (8) `mixed_impulse_bound` and `block_entry_count (C₀, Cext)`; (9) `N₀` after all, `γ < min(δ/8, 0.3δ)`.  No circularity: `C₀` is chosen before `Cstar` and `N`, `m₀` before everything; `Cstar` appears only in the final cap.  The statement's `∃ C c γ C₀ Cstar, ∃ m₀ N₀` is sufficient.  For `large_work_test`: `C c γ` after `Csize, B, meshPower` (they only enter through `block_work_comparison` and the union bound), `N₀` last; `growing_block_test` is used with `δ, σ, T, B, tuning` fixed so all of its witnesses are uniform in `f`.

## 6. Dependency notes
- Open library theorems used: `growing_work_bound` (D14), `removable_work_bound` (D15, derived from NR), `block_work_rescaled` (D16), `prefix_input_from_occupation`, `negative_from_occupation`, `exterior_step_test`/`cube_shape_test` (via `block_partition`/`block_work_comparison`: C5), `projected_virial` (V1), `inner_primitive_comparison` (for `large_work_test`'s hypothesis only, no use of its proof).
- Inside the Blocks files: `construct_entries` and `launch_group_test` do not depend on any other open theorem; `regular_block_geometry` ← `launch_group_test` data only; `regular_crossing` ← `regular_block_geometry` (hypotheses only); `block_rescaling` ← D14/D15 statements via StressParams; `block_absolute_and_score` ← `block_rescaling` + D16; `mixed_impulse_bound` ← `block_absolute_and_score`, `regular_crossing`; `velocity_entry_charge` ← `regular_crossing`, `projected_virial`; `block_entry_count` ← `velocity_entry_charge`, `nominal_removable_bound`, `block_rescaling`; `growing_block_test` ← all of them + `construct_entries` + `launch_group_test` + `transferred_tests`; `large_work_test` ← `growing_block_test`.  The graph is a DAG (no cycle) apart from the tie issue D-tie, which is a hypothesis-form issue, not a logical cycle.

## Decision of the chief (2026-12-24): no change of statement; D-tie and D-bump are settled by truncation

The paper processes ties one group at a time and allows an interval to end between two additions. The frozen `EntryTraceValid` contains this: its last clause is only for `u ∈ Ico 0 b.len`.
**Proved** in `Blocks/Truncate.lean`: `EntryTraceValid.cut`: if `es` is a valid trace of `b`, and `t ∈ [0, b.len]` lies between the entry times on both sides of `l`, then `es.take l` is a valid trace of `b.cut t = {b with len := t}`. Active sets, paths and budgets do not change (`blockActive_cut`, `blockActive_take`, `blockActive_take_end`).

- **D-tie.** Induct on `l`, not on the time: suppose `card (activePrefix b (es.take l)) ≤ budget`, and let `t` be the time of `es[l]`. All consumers apply, as stated, to `b.cut t`, `es.take l` and the time `t` (the cap holds on all of `[0,t]` by monotonicity). First the continuity argument for `mixedImpulse ≤ k H` on `[0,t]`, then `block_entry_count` gives `card ≤ (1+m₀) p + o(p)`; the next entry adds at most `m₀` labels, and `Cstar > m₀ + 2` closes the step. No `tie_jump_bound`, no factor `L^4`.
- **D-bump.** For the truncated trace all entry times are `≤ t = (b.cut t).len`, so `encounterBump` contains no future entry, and the number of its bumps is at most `card (blockActive t) ≤ k`. The library form of `block_entry_count` is used as it is.
- The shortcut D15 ⇐ `nominal_removable_bound` is approved.
