# STRESS-REST: proofs of the remaining Stress statements

Compiled blueprint: `harness/blueprint/lean/StressRest.lean` (816 lines, 53 statements with `sorry`, only `declaration uses sorry` warnings).
Namespace `RepulsiveChaos.StressRest`; it copies (verbatim, move to the library once) the helper definitions of `StressChord.lean`
(`Vu chiU Zu Hu accelSum ind11 thetaW wtI locSecond2 nDot perpW ciInner ciInnerDeriv ciDeriv transitionIntegrand remB..remE accelVec`).
Source of truth: `Coulomb-repulsive.tex` (stress section, D36 of `BLOCKING-D2b.md`, `STRESS.md` D2/D6/D14/D15).
Covered here: `excursion_budget_facts` (D2, `Setting.lean:674`), `transition_correction_bound` (D6), `stress_action_bound` (D3a),
`growing_work_bound` (D14), `removable_work_bound` (D15).  `stress_chord_bound` and `pair_correction_bound` are in `StressChord.lean`.
Those are all the `sorry`s of `Correction.lean`, `Work.lean`, `Setting.lean`.  `stress_three_budgets`, `stress_continuation`: truth only (section 0).

## 0. Truth check (no counterexample; all statements true as stated)

1. `excursion_budget_facts`: TRUE.  Per pair at most `4N^{2D}` retained excursions (`FastProofs.retained_card_le`) of weight `≤ C₀`
   (`FastProofs.excursion_cost_le`), so every level budget and the `sSup` are finite; measurability in `rho` by `excursions_enumerable` on a `C¹`
   extension of `scaledR`; monotone in `s` since `DeepExcursion` only reads `[0,Hs]`; the increment is exactly `deep_exits_increment` with
   `|deriv r| = |<n,W>|`; `excursionBudget p a 0 = 0`.  Edge cases checked: `s = 0`, `i = j` excluded by `Ioi`, `n < 2`.
2. `stress_action_bound`: TRUE, and **it does not use any pressure bound** (no `stress_line_fast`, `stress_line_mix`, `cube_pressure_bound`,
   `cube_plane_bound`, no `stress_three_budgets`).  Its proof is `stress_chord_bound` + `pair_correction_bound` + `transition_correction_bound` +
   `excursion_budget_facts` + `budgetE_le` + absorption of `α A` and `C λ k A` (`λ k ≤ N^{-Δ}`); budgets `W,T,B,Ebud` only appear as right-hand sides,
   and `k ≤ budgetZ` because every budget is `≥ 0`.  So `stressJ < ⊤` is upstream of all three pressure bounds (the decision on finiteness of the chief
   is consistent: `fast_impact_budget`, `fast_passage_bound`, `stress_three_budgets` follow from their `_finite` versions and `stress_action_bound`,
   with the same hypotheses `fixedStressParams`, `N₀ ≤ N`, `StressData`, `s ∈ Icc 0 T`).
3. `transition_correction_bound`: TRUE (paper D36 item 5).  Care point found while writing: the unmatched-crossing cost must be bounded for the
   frame-**summed** integrand `ciSum = ∑_b I_b` (`∑_b sup_τ |I_b|` is not bounded; `∑_b |I_b(τ)| ≤ C_I` at one time is).  `ciSum` is therefore the
   unit of the whole argument (`pair_level_formula`).  The cross term `<D²φ h_u, y>` is only ever bounded in the shell `1/4 ≤ r ≤ 1`, where `S_H ≍ ell`
   (`α·action + C_α U`); on deep excursions it is *not* bounded (small `S_H`), it is removed by the split `I = I1 + I2` (`D²A[n,n] = D²χ[n,n](1,Pw) + 2Dχ[n](0,Pn)`),
   `I1` frozen in `n` (its `D²φ` term is `quad(h_u)`, i.e. the integrand of `U`) and `I2` handled by endpoint values (`excursionAffine`).
4. `growing_work_bound`, `removable_work_bound`: TRUE.  Two care points: (a) the decomposition must interpolate along the chord point `(x_u,v_u)`
   (both coordinates), not `(x_i, v_u)`: then the path `t ↦ (t,x_u,v_u)` has direction `(1,(v_u,·))` which is exactly the free direction controlled by
   `StressScore` (`(∂_t + v·∇_x) D_v²g`); with `(x_i,v_u)` one would need `D_x D_v² g`, which `StressScore` does not control.  (b) `growingImpulse` needs no growing
   structure (nonnegative, `≤` the full sum).  For `removable_work_bound` the test is *not* in the class `StressScore` (jumps in `t` at removals); the
   statement is fine, the proof needs the jump terms (`removalJump`).  Hypothesis `k ≤ T` is used twice (`r > T` count, `1 ≤ T` for the chain rule).
5. `stress_three_budgets`, `stress_continuation`: TRUE (`STRESS.md` D10-D13, `FAST-PROOFS.md`); no new remark.  `stress_continuation` also uses
   `excursion_budget_facts` for continuity of `budgetZ` (first-contact argument).
6. No STATEMENT_ISSUE.  Remarks: (i) `levelBudget` sums over `i<j` only, retained excursions of `(i,j)` (not symmetric) as intended;
   (ii) `excursionBudget` is a sup over tests including `c = ⟨∅,·⟩` (valid), which is how `G9` bounds pure direction changes by `excursionBudget` at `H = 1`;
   (iii) in `removable_work_bound` entries/removals at the same time depend on the value of `m` at that time (`removalJump`, `removedValue` use `m (removal α)`,
   monotone `m`): the writer should check the convention `m t ⊆ m (removal α)` for `t ≤ removal α`, which GrowingList gives.

## 1. Order for the writers (dependencies)

A (`excursion_budget_facts`): A1 → A2 → A3, A4 → A5 → A6/A7 → A8 → A9 → A10 → A11, A12, A13 → A14.
C (`stress_action_bound`): needs A14, `stress_chord_bound`, `pair_correction_bound` (`StressChord.lean`) and B11; C1, C2 early (trivial).
B (`transition_correction_bound`): B0, B1, B2 → B3 → B4; B5 → B6; B7 (uses `StressChord` rem budgets); B8; B9a-d; B10; B11.
D: G1, G2 (need `Pressure`: `stress_line_fast/mix`, `stress_three_budgets`; independent of B); G3, G4, G5, G6 (elementary); G7 (AC), G8, G9 (reuses B2-B8, B10 specialised to
one scalar), G10, G11, G12; R1, R2, R4, R5, R6 (independent of the rest), R3 (after G11), R7.
Moves into the library first: the `FastProofs.lean` lemmas `retained_card_le`, `excursion_cost_le`, `frame_weight_sum`, `retained_tsum_swap`, `lipschitz_deep_excursion_card`.

## 2. Lemmas, proofs, sizes (Lean lines); `[R]` risk, `[=]` elementary

### Part A (D2)
* `c1_extension` 100 [R] (tangent-affine glue; `contDiff_one_iff_deriv`, `HasDerivWithinAt.congr`; the limit of `deriv` at `0`,`T` uses `hf` one-sided).
* `scaledR_c1_extension` 90 (`pos_ode` chain rule for `‖·‖`, `relR > 0`, rescaling `τ/H`; `polyBound` gives `|<n,W>| ≤ 2N^D/H`).
* `retained_horizon` 40 [=], `excursion_weight_measurable` 90 (`ContinuousOn.measurable_piecewise`, continuity of `scaledN`, `frameChi`, parametric `∫_u`), `levelBudget_lt_top` 70.
* `levelBudget_enum` 100 [R], `levelBudget_aemeasurable` 90 [R]; `levelBudget_mono` 40.
* `levelBudget_increment` 140 [R] (`deep_exits_increment` per pair; weight measurable on the closed square, `ENNReal` arithmetic with `∑'` and `Finset.sum`; `integral_scale_div`).
* `excursionBudget_lt_top` 50, `excursionBudget_mono_increment` 80 (`sSup_le`, `le_sSup`, finite so `toReal` subtraction is legitimate), `budgets_continuous_nonneg` 110 [R] (`inf relR > 0` by compactness; dominated integrals),
  `budgetE_le` 30, `budgetZ_zero` 40, `excursion_budget_facts_assembly` 90 (continuity of `budgetZ` via `ContinuousOn` of the monotone `toReal` with Lipschitz modulus `A10`).
* Names to `#check` before use: `deep_exits_increment`, `excursions_enumerable`, `level_coarea`, `crossing_pairs`, `integral_scale_div`, `retained_card_le` (FastProofs M5.3).

### Part B (D6)
* `theta_facts` 80 (`Real.smoothTransition`, monotone; `smoothSwitch_eq_smoothTransition`), `correctionIntegrand_sum_le` 110 (`locA_facts`, `frame_sum 1`, `‖∇φ‖ ≤ 1`).
* `signed_level_coarea` 140 [R] (four `level_coarea` applications; split in two lemmas of 80), `crossing_sum_telescope` 100 (`crossing_pairs`), `pair_level_formula` 140 [R]
  (extension, null sets: `criticalValues_null`, `r 0`, `r (Hs)`; `Icc`/`Ioo`).
* `correctionIntegrand_ftc` 140 [R] (AC of the composite; `a.v` AC by `vel_ode`; differentiation under `∫_u`), `shallow_part_le` 130 [R] (Fubini in `(ρ,τ)`; disjoint interiors per level).
* `shell_derivative_budget` 150 → split: pointwise `ciDeriv` majorant 110, integrated bound with `remB_budget`, `remCD_budget`, `remE_budget`, cross term via `hessian_symm`
  and Cauchy-Schwarz 110 [R].
* `fast_endpoint_excursions` 110 [R] (`level_coarea` with `w = 1_{‖W‖>1}`; relation `ell·|W| dτ = λH^{-2}|relV| du`; `dimForce ≥ cλ` on `[1/2,1]`).
* `correctionIntegrand_split` 80 (`locA_facts`; `integral_add`), `retained_i1_variation` 140 [R] (`rankOne_sine`; split: n-change 70, frozen FTC 70),
  `retained_i2_variation` 140 [R] (min-χ comparison as in `FastProofs.affine_frame_le`), `i1CoreDeriv_le` 110, `frozen_level_budget` 130 [R] (`retained_tsum_swap`, `remB_budget`, definition of `chordBudgetU`).
* `transition_correction_bound_assembly` 140 (`transition_eq`, `Finset.sum_comm`, classify complete excursions: shallow / deep-fast / deep-retained, `excursionBudget` dominates the retained part:
  `ell ∫ρ levelBudget ≤ excursionBudget` since `ell·(dir+affine)` is the summand, the test `c` valid, `speedScale H`, `d ∈ {1,2}`).

### Part C (D3a): `budgetZ_ge` 40, `absorb_aux` 15 [=], `action_le_budgetZ` 120, `stress_action_bound_assembly` 90 (`sSup_le`, `ENNReal.ofReal_toReal`, `action_facts`).

### Part D (D14, D15)
* `growingImpulse_le_full` 50, `full_impulse_bound` 150 → split slow shells 120 [R] + fast and small shells 80; `chord_interpolation` 70, `growing_spatial_term` 90,
  `growing_fast_part` 70, `transverse_budget` 70, `radial_ibp` 140 [R], `radial_remainder_budget` 150 → split 80 + 80 [R], `growing_transition_budget` 150 → split: coarea/unmatched 70,
  shallow 70, deep 100 [R] (reuse B2-B8 with `K` in place of `∑_b I_b`; same signed coarea lemma), `growing_endpoint_cost` 30, `growing_work_budget_form` 90, `growing_work_bound_assembly` 120.
* `bump_packing` 120 [R] (1-separated sets in `ℝ⁶`), `removable_slice_score` 150 [R] (split: chain rule for `z = ((x-tv)/T,v)` 80, bounds 70), `removable_budget_form` 150 → split into `JumpScore` generalisation of
  `radial_ibp` 140 [R] and jump term 110 [R] (the longest piece of the file), `removal_jump_count` 120, `removed_value_budget` 140 [R], `absorb_removal` 15 [=], `removable_work_bound_assembly` 100.

Estimated total about 5000 Lean lines, of which Part B 1500, Part D 2000 (the `G`-lemmas are the B-pipeline specialised to one scalar; write B first).

## 3. Quantifier order and other checks
* Every `∃ C` (and `∃ N₀`) precedes `∀ {n d} p a P H s c ...`; in `shell_derivative_budget`, `transition_correction_bound_assembly`, `radial_remainder_budget`,
  `growing_transition_budget` the constant depends only on the listed parameters (`α, σ, B`).  `removable_budget_form` has `C = C(σ,B,C_bump)`.
* `levelBudget_increment` has an absolute constant; `excursionBudget_lt_top` an absolute constant times `N^{2D}`.
* `stress_action_bound_assembly`: `C` and `N₀` depend on `D, Δ, σ, B` only (through `action_le_budgetZ`, `α = 1/4`).
* `StressScore` bounds hold only for `t ∈ Icc 0 T`; lemmas that evaluate `velHess` at a time (`growing_endpoint_cost`) carry `t₀ ∈ Icc 0 T`.
* `Pressure.lean` statements needed by D: `stress_line_fast`, `stress_line_mix`, `stress_three_budgets`, `stress_continuation` (all require `stressJ < ⊤`, supplied by `stress_action_bound`).

## Correction 2026-12-24 (dot W1): B9a `correctionIntegrand_split`

The hypothesis `b ∈ c.frames` is added: `c.Valid` says nothing about `c.test b` for other `b`, and then an integral along the chord may diverge (counterexample of W1: `d = 1`, `φ(t,x) = x + t/x`). All uses are sums over `c.frames`. Library name: `correctionIntegrand_split_of_mem`.
The same hypothesis is added to B5 `correctionIntegrand_ftc` (chief).

## Correction 2026-12-24 (R4, found by haikuC39, checked by the chief)

`removal_jump_count` (R4): hypothesis `∀ α, b.removal α ∈ Icc 0 p.T` added; it is part of `RemovableBumps.Valid`, which every use has. Without it the free-coordinate distance `|(t/T) w|` is not bounded. No frozen statement changes.

* **R2** `removable_slice_score` (haikuC39): hypothesis `0 ≤ Cb` added. For `b.m = 0` the validity is empty and the bound `C (1 + Cb)` would be negative for `Cb < -1`.
* **R3** `removable_budget_form` (chief): hypothesis `0 ≤ Cb` added, same reason as R2. Route corrected: the budgets are used once on the whole interval, not on each removal-free interval, because the excursion budget is not additive in time. The scalar `K` is treated as piecewise absolutely continuous with finitely many jumps.
