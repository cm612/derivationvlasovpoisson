import RepulsiveChaos.Blocks.Endgame
import RepulsiveChaos.Blocks.Truncate
import RepulsiveChaos.Blocks.Exterior
import RepulsiveChaos.Step.Rest.SmallComponentWork

/-!
# Split of the block-test lemmas (`encounter_bump_family`, `bump_sum_identity`, `capped_bounds`, `block_work_comparison`)

Four parts, every lemma with a docstring (route, size, library names).  Lemma statements are final up to the STATEMENT_ISSUES below.
Library facts used by exact name (all with `.olean`): `blockPath_regular`, `sameLaunchGroup_equivalence`, `launchGroup_eq_of_same`,
`initialBlockSet_union_of_groups`, `blockActive_closed`, `physicalPairForce_le`, `physicalPairForce_nonneg`, `physicalPairForce_measurable`,
`blockActive_indicator_measurable`, `integrableOn_of_meas_bdd`, `coreForce_bound`, `coreForce_odd`, `EntryTraceValid.cut`, `blockActive_take`,
`blockActive_take_end`, `PhysicalBlock.cut`, `enterMoment`, and the consumers `regular_block_geometry`, `regular_crossing`, `velocity_entry_charge`,
`mixed_impulse_bound`, `block_absolute_and_score`, `block_entry_count`, `StepRest.small_component_work`, `projected_virial`.

STATEMENT_ISSUES (all in `block_work_comparison`, LW2; the others are unchanged):
(1) `t₀+len ≤ T` is missing (the score is only controlled on the padded window; in `large_work_test`, `t ≤ T`).
(2) `β` is only required to start at `t₀`, end at `t₀+len` and consist of steps of `shortIntervals`; consecutiveness is not assumed
    (a list that skips steps has `largeWork` missing the skipped steps, the comparison is false).  Add `β.IsChain (fun p q => p.2 = q.1)`.
(3) The geometric hypotheses of `capped_bounds` (launch properties: free ball counts at `10 gR`, `omitted`, initial set and group sizes) are missing:
    `goodInitial` is only the existence of an entire trajectory, and without a far-row force bound a small component meeting `B` can have an arbitrarily
    large exterior impulse, so `‖work‖ ≤ C(s²+sD)` fails.  `growing_block_test` does not export them (its `omitted` is existential), so
    `large_work_test` must rebuild `(omitted, es)` from `launch_event_transfer` + `construct_entries` + `capped_bounds` and apply LW2 to that.
(4) The right-hand side needs a factor `(logScale N)^K` (from `regular_crossing`: `regularCrossWork ≤ C L^K s² (...)`), which `large_work_test_assembly` absorbs.
The corrected statement is the last lemma of Part LW below (`block_work_comparison`, namespace `BlockTestSplit`).
-/

namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-! ## Part EB. `encounter_bump_family` (EB1): the encounter bumps as a removable family -/

/-- Ungated bump of the encountered label `j`, in physical variables (the factor of `encounterBump`). -/
noncomputable def bumpAt (ψ : Pos → ℝ) (b : PhysicalBlock N) (j : Fin N) (u : ℝ) (z : Phase) : ℝ :=
  ψ (((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2 - (blockInitial b j).1)) *
    ψ ((bumpW b.δ N)⁻¹ • (z.2 - (blockInitial b j).2))

/-- The encounter entries of a trace, each with its encountered label `j` (cause `encounter i j`), in list order. -/
noncomputable def encList (es : List (GroupEntry N)) : List (GroupEntry N × Fin N) :=
  es.filterMap (fun e => match e.cause with
    | .encounter _ j => some (e, j)
    | .velocity _ => none)

/-- The bump profile `ψ ⊗ ψ` on the phase space. -/
noncomputable def bumpPair (ψ : Pos → ℝ) (w : Phase) : ℝ := ψ w.1 * ψ w.2

/-- Centre of the bump of the encountered label `j`, in the stress coordinates `(x/(HW), v/W)` of its initial mark. -/
noncomputable def encCenter (b : PhysicalBlock N) (j : Fin N) : Phase :=
  (((blockH N * bumpW b.δ N)⁻¹) • (blockInitial b j).1, (bumpW b.δ N)⁻¹ • (blockInitial b j).2)

/-- (EB1a) The profile `ψ ⊗ ψ` is a valid removable bump: `C^∞` (so `C³`), supported in `phaseEuclideanNorm ≤ 20` (it vanishes if `‖w.1‖ ≥ 10` or `‖w.2‖ ≥ 10`,
and `phaseEuclideanNorm w > 20` forces `max ≥ 20/√2 > 14`), and derivatives up to order `3` bounded by a constant `Cbump` that depends on `ψ` only (compact support:
`iteratedFDeriv` is continuous with compact support, hence bounded: `HasCompactSupport.iteratedFDeriv`, `Continuous.bounded_above_of_compact_support`; take the maximum over `j ≤ 3`).  [~45 lines]
Edges: `ψ ≡ 1` on `‖x‖ ≤ 5` is not used here. -/
theorem bumpPair_valid (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ Cbump : ℝ, 0 ≤ Cbump ∧ ContDiff ℝ 3 (bumpPair ψ) ∧
      (∀ w : Phase, 20 < phaseEuclideanNorm w → bumpPair ψ w = 0) ∧
      ∀ (w : Phase) (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (bumpPair ψ) w‖ ≤ Cbump := by
  sorry

/-- (EB1b) Count: if all entry times are `≤ b.len`, the number of encounter entries is at most `card (blockActive b es b.len)`.  Route: the labels of distinct entries are disjoint
(`Disjoint before e.labels`, and `before` contains the labels of every earlier entry), nonempty (`j ∈ launchGroup j`, `Relation.ReflTransGen.refl`), and contained in `blockActive b es b.len`
(all entries are active at `len`: `List.filter_eq_self`); so `(encList es).length ≤ ∑ card labels ≤ card (blockActive …)` (`Finset.card_biUnion` over indices, injectivity of `Fin`-indexing).  [~60 lines]
Edges: `es = []`: `0 ≤ card`; `N = 0`: `es = []` since `Fin 0` is empty. -/
theorem encList_length_le (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hall : ∀ e ∈ es, e.time ≤ b.len) :
    (encList es).length ≤ (blockActive b es b.len).card := by
  sorry

/-- (EB1c) Distinct encounter entries have encountered labels in different launch groups: for `a ≠ a'`, `¬ sameLaunchGroup (blockInitial b) j_a j_{a'}`.
Route: the entry with the larger index has labels `= launchGroup (j)` disjoint from `before ⊇ labels` of the earlier entry `= launchGroup j'`; if `j ~ j'` then `launchGroup j = launchGroup j'`
(`launchGroup_eq_of_same`) and `j ∈ both` (refl), contradiction; positions in `encList` vs indices in `es`: `List.filterMap` is monotone in indices.  [~60 lines]
Edge: `a = a'` excluded (`sameLaunchGroup` is reflexive). -/
theorem encList_not_sameGroup (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (a a' : ℕ) (ha : a < (encList es).length) (ha' : a' < (encList es).length) (hne : a ≠ a') :
    ¬ sameLaunchGroup b.δ (blockInitial b) (encList es)[a].2 (encList es)[a'].2 := by
  sorry

/-- (EB1d) Separation of the centres: if `j, j'` are in different launch groups at `blockInitial b` and `N ≥ 1`, then `1 ≤ phaseEuclideanNorm (encCenter b j - encCenter b j')`
(not `sameLaunchGroup` gives `¬ launchGroupEdge`: `pairDist > 100 H W` or `pairSpeed > 100 W`; so one of `‖Δx‖/(HW)`, `‖Δv‖/W` exceeds `100`, and `phaseEuclideanNorm ≥ max`).  [~35 lines]
Edges: `H W > 0` needs `N ≥ 1` (`blockH = (N^{-1/3})^{1/2}`, `bumpW = N^{-1/12-δ/100}`, both `0` at `N = 0`); `j = j'` is excluded because `sameLaunchGroup` is reflexive. -/
theorem encCenter_separated (b : PhysicalBlock N) (hN : 1 ≤ N) (j j' : Fin N)
    (h : ¬ sameLaunchGroup b.δ (blockInitial b) j j') :
    1 ≤ phaseEuclideanNorm (encCenter b j - encCenter b j') := by
  sorry

/-- (EB1e) `encounterBump` as a sum over the encounter list: `encounterBump ψ b es u z = W² ∑_{(e,j) ∈ encList es} (if u < e.time then bumpAt ψ b j u z else 0)`
(induction on `es`; velocity entries give `0`, encounter entries give the summand).  [~25 lines] -/
theorem encounterBump_eq_sum (ψ : Pos → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (z : Phase) :
    encounterBump ψ b es u z = (bumpW b.δ N)^2 *
      ((encList es).map (fun p => if u < p.1.time then bumpAt ψ b p.2 u z else 0)).sum := by
  sorry

/-- (EB1f) Change of variables to the stress coordinates (pure algebra, `core = coreRadius`, `W = bumpW`, `Tnom = localTime = H W / core`; `N ≥ 1` so that `core, W, H > 0`):
`bumpAt ψ b j (core s/W) (core • z.1, W • z.2) = bumpPair ψ (freeCoordinate (localTime b.δ N) s z - encCenter b j)`
(first factor: `(HW)⁻¹ (core z.1 - (core s/W) W z.2 - x_j(0)) = (Tnom)⁻¹ (z.1 - s z.2) - x_j(0)/(HW)`; second: `W⁻¹ (W z.2 - v_j(0)) = z.2 - v_j(0)/W`), and
`core s/W < τ ↔ s < W τ/core`.  [~35 lines] -/
theorem bumpAt_stress (ψ : Pos → ℝ) (b : PhysicalBlock N) (hN : 1 ≤ N) (j : Fin N) (s : ℝ) (z : Phase) (τ : ℝ) :
    bumpAt ψ b j (coreRadius b.δ N * s / bumpW b.δ N) (coreRadius b.δ N • z.1, bumpW b.δ N • z.2) =
        bumpPair ψ (freeCoordinate (localTime b.δ N) s z - encCenter b j) ∧
      (coreRadius b.δ N * s / bumpW b.δ N < τ ↔ s < bumpW b.δ N * τ / coreRadius b.δ N) := by
  sorry

/-- (EB1) `encounter_bump_family` (statement unchanged).  Assembly: `Cbump` from EB1a; `m := (encList es).length`, `center a := encCenter b (encList es)[a].2`, `removal a := W (encList es)[a].1.time / core`,
`bump a := bumpPair ψ`.  Validity: `m ≤ p.k` from EB1b and the cap; `removal ∈ Icc 0 p.T` since `e.time ∈ Icc 0 b.len` (first clause of `EntryTraceValid`), `core, W > 0`, `p.T = len W/core`;
separation from EB1c + EB1d; regularity and support from EB1a.  Identity: EB1e at `u = core s/W`, `z ↦ (core z.1, W z.2)`, then EB1f termwise and `Fin.sum_univ_get`/`List.sum_ofFn` to turn the list sum into the `Fin m` sum.
Case `N = 0`: `es = []`, `bu.m = 0`, both sides are `0`.  [~50 lines] -/
theorem encounter_bump_family (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ Cbump : ℝ, 0 ≤ Cbump ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)), EntryTraceValid b es →
    (∀ e ∈ es, e.time ≤ b.len) →
    ∀ p : StressParams, p.N = N → p.k = blockBudget b → p.T = b.len*bumpW b.δ N/coreRadius b.δ N →
    (blockActive b es b.len).card ≤ blockBudget b →
    ∃ bu : RemovableBumps, bu.Valid p Cbump ∧
      ∀ s ∈ Icc 0 p.T, ∀ z : Phase,
        (bumpW b.δ N)^2*nominalRemovableTest (localTime b.δ N) bu (s,z) =
          encounterBump ψ b es (coreRadius b.δ N*s/bumpW b.δ N) (coreRadius b.δ N • z.1, bumpW b.δ N • z.2) := by
  sorry

/-! ## Part BE. `bump_sum_identity` (BE4)

Notation.  `B u = blockActive b es u`, `a_i = enterMoment b es i` (`= 0` on `initialBlockSet`, the activation time otherwise, `= len` if `i` is never active), `W = bumpW`, `H = blockH`,
`z_i(u) = blockPath b u i`, `acc_i(u) = force b.δ b.σ (blockPath b u) i`, and for an encounter entry `(e, j)` of `encList es`: `bumpAt j u z` the ungated bump, so that
`encounterBump u z = W² ∑_{(e,j)} 1[u < e.time] bumpAt j u z` (EB1e).  Route of D33 (tex l.1350-1375): one FTC per pair `(e,i)` on `[a_i, min(t, e.time)]`
(free transport kills `∂_u + v·∇_x`: the argument of the first `ψ` has derivative `-u a/(HW)` along a path and `∇_v` of the first factor is `-u/(HW) ∇ψ`), the bump of `e` vanishes
at the entry point of every label of another launch group (entering labels add nothing), and at the removal time `e.time` the trigger `i` is on the plateau (`bumpAt = 1`),
so each removal loses `≥ W²`.  Sum over the pairs, split the accelerations into active mates (`blockSigned`) and exterior labels (`≤ Cψ W` times `blockExterior`).
-/

/-- Number of encounter entries up to time `t` (copy of `BlocksProofs.encounterCount`). -/
noncomputable def encounterCount (es : List (GroupEntry N)) (t : ℝ) : ℕ :=
  (es.filter (fun e => decide (e.time ≤ t ∧ ∃ i j, e.cause = EntryCause.encounter i j))).length

/-- Value of the pair derivative: `⟨acc_i(u), ∇_v bumpAt j u (z_i(u))⟩`. -/
noncomputable def bumpDeriv (ψ : Pos → ℝ) (b : PhysicalBlock N) (j i : Fin N) (u : ℝ) : ℝ :=
  inner ℝ (force b.δ b.σ (blockPath b u) i)
    (gradient (fun w => bumpAt ψ b j u ((blockPath b u i).1, w)) (blockPath b u i).2)

/-- Total bump mass of the active labels. -/
noncomputable def bumpPhi (ψ : Pos → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, encounterBump ψ b es u (blockPath b u i)

/-- Mass removed by the encounter entries up to `t`: at its removal time each encounter entry `(e,j)` removes the bump values of the labels active strictly before `e.time`. -/
noncomputable def bumpRem (ψ : Pos → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) : ℝ :=
  (bumpW b.δ N)^2 * (((encList es).filter (fun p => p.1.time ≤ t)).map (fun p =>
    ∑ i ∈ (blockActive b es t).filter (fun i => enterMoment b es i < p.1.time),
      bumpAt ψ b p.2 p.1.time (blockPath b p.1.time i))).sum

/-- Copy of `BlocksProofs.bump_separation_plateau` (BE3, statement identical, proved elsewhere): (a) the bump of an entry `e'` vanishes at a label of another launch group that satisfies the velocity guard on `[0,u]`;
(b) for an encounter entry `e = (i,j)` both `ψ`-factors at `i` equal `1` at `e.time`. -/
theorem bump_separation_plateau (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N → ∀ es, EntryTraceValid b es →
      (∀ e' ∈ es, ∀ u ∈ Icc 0 b.len, ∀ l, (∀ s ∈ Icc 0 u, ‖(blockPath b s l).2-(blockInitial b l).2‖ ≤ b.C₀*blockH N) →
        ¬ sameLaunchGroup b.δ (blockInitial b) l (causeLabel e'.cause) →
        encounterBump ψ b [e'] u (blockPath b u l) = 0) ∧
      (∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j →
        ψ (((blockH N*bumpW δ N)⁻¹) • ((blockPath b e.time i).1-e.time • (blockPath b e.time i).2-(blockInitial b j).1)) = 1 ∧
        ψ ((bumpW δ N)⁻¹ • ((blockPath b e.time i).2-(blockInitial b j).2)) = 1) := by
  sorry

/-- (BS0) `0 ≤ bumpAt ≤ 1`, `bumpAt` is `C^∞` in `(u, z)` (composition of the smooth `ψ` with affine maps), and `encounterBump` is differentiable in `v` with
`gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2 = W² ∑_{(e,j)} 1[u<e.time] • gradient (fun v => bumpAt ψ b j u (z.1,v)) z.2` (linearity of `gradient`, gate independent of `v`).  [~30 lines] -/
theorem bumpAt_basic (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (j : Fin N) :
    (∀ u z, 0 ≤ bumpAt ψ b j u z ∧ bumpAt ψ b j u z ≤ 1) ∧
    (∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase => bumpAt ψ b j u p)) ∧
    ∀ (es : List (GroupEntry N)) (u : ℝ) (z : Phase),
      gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2 =
        (bumpW b.δ N)^2 • ((encList es).map (fun p => if u < p.1.time then
          gradient (fun v => bumpAt ψ b p.2 u (z.1,v)) z.2 else 0)).sum := by
  sorry

/-- (BS1) Free transport along a path: if `x' = v`, `v' = a` at `u` then
`d/du bumpAt ψ b j u (x u, v u) = ⟨a u, ∇_v bumpAt ψ b j u (x u, v u)⟩` at fixed `x`-argument `x u`, `u` frozen.
Route: `bumpAt = ψ(α(u,x,v)) ψ(β(v))`, `α = (HW)⁻¹ (x - u v - x_j(0))`, chain rule `HasDerivAt.comp`: `α' = (HW)⁻¹ (v - v - u a) = -u (HW)⁻¹ a`, `β' = W⁻¹ a`;
`∇_v` of the first factor is `-u (HW)⁻¹ ∇ψ ⊗ ψ(β)` (`HasFDerivAt` + `gradient_eq` via `InnerProductSpace.toDual`), of the second `ψ(α) W⁻¹ ∇ψ`; the two agree.  [~50 lines]
Edge: `u = 0`; `H W > 0` is not needed for the identity itself (division by `0` is `0` in Lean on both sides). -/
theorem bumpAt_hasDerivAt (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (j : Fin N)
    (x v a : ℝ → Pos) (u : ℝ) (hx : HasDerivAt x (v u) u) (hv : HasDerivAt v (a u) u) :
    HasDerivAt (fun r => bumpAt ψ b j r (x r, v r))
      (inner ℝ (a u) (gradient (fun w => bumpAt ψ b j u (x u, w)) (v u))) u := by
  sorry

/-- (BS2) The acceleration of a label is continuous in time on a good block: `u ↦ force b.δ b.σ (blockPath b u) i` (`blockPath_regular`: continuous path with distinct positions;
`coreForce` is continuous, `coreForce_bound`).  Also its `HasDerivAt` for the path `(blockPath b u i).1' = (blockPath b u i).2`, `(…).2' = force …` (from `field`, `hasDerivAt_pi`).  [~30 lines] -/
theorem path_facts (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (i : Fin N) :
    Continuous (fun u => force b.δ b.σ (blockPath b u) i) ∧
    ∀ u, HasDerivAt (fun r => (blockPath b r i).1) (blockPath b u i).2 u ∧
      HasDerivAt (fun r => (blockPath b r i).2) (force b.δ b.σ (blockPath b u) i) u := by
  sorry

/-- (BS3) Pair FTC: for `0 ≤ a ≤ c`, `bumpAt ψ b j c (z_i c) - bumpAt ψ b j a (z_i a) = ∫_{[a,c]} bumpDeriv ψ b j i u du`
(`intervalIntegral.integral_eq_sub_of_hasDerivAt` with BS1, BS2 and continuity of the derivative: `gradient` of a smooth function is continuous; `Icc` vs `Ioc` null set).  [~35 lines] -/
theorem bumpAt_pair_ftc (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (j i : Fin N) (a c : ℝ) (hac : a ≤ c) :
    bumpAt ψ b j c (blockPath b c i) - bumpAt ψ b j a (blockPath b a i) =
      ∫ u in Icc a c, bumpDeriv ψ b j i u := by
  sorry

/-- (BS4) Activation: for `u ∈ [0,len]`, `i ∈ B u ↔ i ∈ B len ∧ a_i ≤ u`, and `a_i ∈ [0,len]`  (same statement as `MixedSplit.mem_blockActive_iff_enterMoment`, MS15: `B` is monotone, and `{u | i ∈ B u}` is closed on `[0,len]`, `blockActive_closed`-style, so its infimum is attained).  [~50 lines] -/
theorem mem_blockActive_iff_enterMoment' (b : PhysicalBlock N) (es : List (GroupEntry N)) (hv : EntryTraceValid b es)
    (hlen : 0 ≤ b.len) (i : Fin N) :
    enterMoment b es i ∈ Icc 0 b.len ∧
    ∀ u ∈ Icc 0 b.len, (i ∈ blockActive b es u ↔ i ∈ blockActive b es b.len ∧ enterMoment b es i ≤ u) := by
  sorry

/-- (BS5) Entering labels miss the remaining bumps: for `N ≥ N₀`, `e ∈ es` an encounter entry with encountered label `j`, `l ∈ B len` with `l ∉ e.labels` and `a_l < e.time`:
`bumpAt ψ b j a_l (z_l a_l) = 0`.  Route: `l ∉ e.labels = launchGroup j`, hence `¬ sameLaunchGroup l j` (`launchGroup_eq_of_same`, symmetric); the velocity guard on `[0,a_l]`: for `s < a_l`, `l ∉ B s` (BS4) so the second clause of
`EntryTraceValid` gives `‖v_l(s) - v_l(0)‖ ≤ C₀ H`, at `s = a_l` by continuity of the path; BE3(a) for the one-entry list `[e]` at `u = a_l < e.time` where the gate is open: `encounterBump ψ b [e] a_l z = W² bumpAt …`, `W > 0`.  [~45 lines]
Edge: `a_l = 0` (initial label): the guard is trivial; `l ∈ initialBlockSet` is disjoint from `e.labels`. -/
theorem bump_zero_at_entry (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC₀ : 0 < C₀) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j →
        ∀ l ∈ blockActive b es b.len, l ∉ e.labels → enterMoment b es l < e.time →
          bumpAt ψ b j (enterMoment b es l) (blockPath b (enterMoment b es l) l) = 0 := by
  sorry

/-- (BS6) The trigger lies strictly inside and on the plateau: for an encounter entry `e = (i,j)`: `0 < e.time`, `a_i < e.time` and `bumpAt ψ b j e.time (z_i e.time) = 1`.
Route: plateau is BE3(b).  `0 < e.time`: at `u = 0` the pair `(i,j)` with `pairDist ≤ gR`, `pairSpeed ≤ W` is a launch edge (`gR = L D ≤ 100 H W = 100 N^{-1/4-δ/100}`, `W ≤ 100 W`), so `sameLaunchGroup i j`, contradicting `j ∉ before ∋ i`
(initial set is a union of groups: `initialBlockSet_union_of_groups`; `i ∈ before` and `before` is a union of groups: `blockActive_closed`).  `a_i < e.time`: `i ∈ before` gives `a_i ≤ e.time`; if `a_i = e.time > 0`, then for `u < e.time` the guard holds and
BS5-type vanishing (BE3(a), `i ∉ e.labels`) gives `bumpAt j u (z_i u) = 0`, and continuity as `u ↑ e.time` contradicts the value `1`.  [~70 lines] -/
theorem trigger_strict (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j →
        0 < e.time ∧ enterMoment b es i < e.time ∧ bumpAt ψ b j e.time (blockPath b e.time i) = 1 := by
  sorry

/-- (BS7) Pair balance (the per-pair identity), for `t ∈ [0,len]`, `i ∈ B t`, `(e,j) ∈ encList es` (with `N ≥ N₀`):
`(if t < e.time then bumpAt j t (z_i t) else 0) + (if e.time ≤ t ∧ a_i < e.time then bumpAt j e.time (z_i e.time) else 0) = ∫_{[0,t]} (if a_i ≤ u ∧ u < e.time then bumpDeriv ψ b j i u else 0)`.
Cases: `t < e.time`: FTC (BS3) on `[a_i, t]` with `bumpAt j a_i (z_i a_i) = 0` (BS5, `i ∉ e.labels` since `a_i ≤ t < e.time`; for `i ∉ e.labels` is automatic: labels of `e` enter exactly at `e.time`);
`e.time ≤ t`, `a_i < e.time`: FTC on `[a_i, e.time]`; `e.time ≤ a_i`: both sides `0`.  [~60 lines] -/
theorem pair_balance (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (hC₀ : 0 < C₀) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len, ∀ i ∈ blockActive b es t, ∀ p ∈ encList es,
        (if t < p.1.time then bumpAt ψ b p.2 t (blockPath b t i) else 0) +
          (if p.1.time ≤ t ∧ enterMoment b es i < p.1.time then bumpAt ψ b p.2 p.1.time (blockPath b p.1.time i) else 0) =
        ∫ u in Icc 0 t, (if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0) := by
  sorry

/-- (BS8) Mass balance: for `t ∈ [0,len]`: `bumpPhi t + bumpRem t = ∫_{[0,t]} ∑_{i ∈ B u} ⟨acc_i(u), A u (z_i u)⟩`, `A u z = ∇_v encounterBump ψ b es u (z.1,·)`.
Route: sum BS7 over `i ∈ B t` and `p ∈ encList es` (weights `W²`), exchange `∑_i ∫ = ∫ ∑_i` and `1[a_i ≤ u] = 1[i ∈ B u]` for `i ∈ B t`, `u ∈ [0,t]` (BS4), expand `A` by BS0; the integrands are bounded and measurable
(`integrableOn_of_meas_bdd`, `measurable_filter_sum`, `measurableSet_mem_blockActive`, bounded by `N W² K ‖acc‖`, `‖acc‖ ≤ N q ε⁻²`).  [~70 lines] -/
theorem mass_balance (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (hC₀ : 0 < C₀) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        bumpPhi ψ b es t + bumpRem ψ b es t =
          ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i)
            (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2) := by
  sorry

/-- (BS9) Removal loss: `bumpRem ψ b es t ≥ W² * encounterCount es t`.  Each encounter entry with `e.time ≤ t` contributes `W² ∑_{i ∈ B t, a_i < e.time} bumpAt ≥ W² · bumpAt (trigger) = W²` (BS6, `bumpAt ≥ 0`, trigger `∈ before ⊆ B(e.time) ⊆ B t`
by the ordering clause of `EntryTraceValid`); `encounterCount es t = ((encList es).filter (e.time ≤ t)).length` by induction on `es`.  [~45 lines] -/
theorem removal_loss (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (bumpW b.δ N)^2 * (encounterCount es t : ℝ) ≤ bumpRem ψ b es t := by
  sorry

/-- (BS10) Force split (pure algebra): for `B : Finset (Fin N)`, `Z : Config N`, vectors `A i`:
`∑_{i∈B} ⟨force i, A i⟩ = ∑_{i∈B} ∑_{j ∈ B, i<j} ⟨q • coreForce (x_i - x_j), A i - A j⟩ + ∑_{i∈B} ⟨∑_{l ∉ B} q • coreForce (x_i - x_l), A i⟩`
(`force = q ∑_{j≠i} coreForce`, split `j ∈ B`, `j ∉ B`; in the `B`-part pair `(i,j)` with `(j,i)` using `coreForce_odd`: `⟨K(x_i-x_j), A i⟩ + ⟨K(x_j-x_i), A j⟩ = ⟨K(x_i-x_j), A i - A j⟩`; `Finset.sum_comm`, `Finset.sum_filter`).  [~45 lines] -/
theorem force_split (δ σ : ℝ) (Z : Config N) (B : Finset (Fin N)) (A : Fin N → Pos) :
    ∑ i ∈ B, inner ℝ (force δ σ Z i) (A i) =
      ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j),
        inner ℝ (charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1)) (A i - A j) +
      ∑ i ∈ B, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ B),
        charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z l).1)) (A i) := by
  sorry

/-- (BS11) Packing in the phase space: `1`-separated points (`phaseEuclideanNorm` of differences `≥ 1`) in a ball of radius `20` have cardinality `≤ K`, a universal constant
(map each point to the integer cell of side `1/3` of its coordinates, `Int.floor`; cells are at most `121^6`, at most one point per cell because a cell has diameter `√6/3 < 1`).  [~50 lines] -/
theorem phase_packing : ∃ K : ℕ, ∀ (S : Finset Phase) (c : Phase),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ phaseEuclideanNorm (x - y)) →
    (∀ x ∈ S, phaseEuclideanNorm (x - c) ≤ 20) → S.card ≤ K := by
  sorry

/-- (BS12) Gradient bound: `‖∇_v encounterBump ψ b es u (z.1,·)(z.2)‖ ≤ Cψ W` for `u ∈ [0,len]`, `len ≤ H`, all `z`, with `Cψ` depending on `ψ` only.
Route: BS0 (formula), `|1[u<e.time] ∇_v bumpAt| ≤ (u/(HW) + 1/W) sup‖∇ψ‖ ≤ 2 sup‖∇ψ‖/W` (as `u ≤ H`), and only the entries with `phaseEuclideanNorm (P - center_e) ≤ 20` (`P = ((z.1-u z.2)/(HW), z.2/W)`) contribute;
their centres are `1`-separated (EB1c, EB1d) so at most `K` of them (BS11); total `≤ W² K 2 sup‖∇ψ‖/W`.  `N ≥ 1`.  [~60 lines]
Edge: `u = len = H`; entries with `e.time ≤ u` are gated off, which only reduces the sum. -/
theorem bump_gradient_bound (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : PhysicalBlock N, 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es →
      ∀ u ∈ Icc 0 b.len, ∀ z : Phase,
        ‖gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2‖ ≤ Cψ * bumpW b.δ N := by
  sorry

/-- (BS13) Exterior term: for `t ∈ [0,len]`, with `Cψ` from BS12,
`|∫_{[0,t]} ∑_{i∈B u} ⟨∑_{l ∉ B u} q • coreForce (x_i - x_l), A u (z_i u)⟩| ≤ Cψ W · physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t`
(pointwise `|⟨v, w⟩| ≤ ‖v‖‖w‖`, `‖∑ q coreForce‖ ≤ ∑ physicalPairForce`; integrability: integrand bounded by `N² q ε⁻² Cψ W` and measurable, `physicalPairForce_measurable`, `measurable_filter_sum`, `blockActive_indicator_measurable`, `integrableOn_of_meas_bdd`;
the exterior integral itself is integrable for the same reason, otherwise `∫ = 0` would break the inequality).  [~55 lines] -/
theorem exterior_term_le (ψ : Pos → ℝ) (hψ : EntryBump ψ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : PhysicalBlock N, b.σ = σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      |∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1))
          (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)| ≤
        Cψ * bumpW b.δ N * physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t := by
  sorry

/-- (BS14) The signed term: `∫_{[0,t]} ∑_{i∈B u} ∑_{j∈B u, i<j} ⟨q coreForce (x_i-x_j), A u z_i - A u z_j⟩ = blockSigned b es t A` (definitional, `blockSigned` unfolds to this integrand), so by BS10 and the splitting
`∫ ∑⟨acc, A⟩ = blockSigned … + ∫ ∑⟨ext, A⟩` (integrability of both pieces as in BS13).  [~25 lines] -/
theorem integral_split (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (A : ℝ → Phase → Pos)
    (hint1 : IntegrableOn (fun u => ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i) (A u (blockPath b u i))) (Icc 0 t))
    (hint2 : IntegrableOn (fun u => ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1)) (A u (blockPath b u i))) (Icc 0 t))
    (hint3 : IntegrableOn (fun u => ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
        inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (A u (blockPath b u i) - A u (blockPath b u j))) (Icc 0 t)) :
    ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i) (A u (blockPath b u i)) =
      blockSigned b es t A +
      ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1)) (A u (blockPath b u i)) := by
  sorry

/-- (BE4) `bump_sum_identity` (statement unchanged).  Assembly: `N₀` from BS5-BS9; `Cψ` from BS12/BS13 (maximum).  For `t ∈ [0,len]`: `bumpPhi t ≥ 0` (each `encounterBump ≥ 0`), so by BS8 and BS9
`W² count ≤ bumpPhi t + bumpRem t = ∫ ∑⟨acc, A⟩ = blockSigned + ∫ ∑⟨ext, A⟩ ≤ |blockSigned| + Cψ W · physicalExterior(blockActive) ≤ |blockSigned| + Cψ W · blockExterior`
(BS13, and `blockExterior = physicalExterior (blockActive) + physicalExterior (final set) ≥ physicalExterior (blockActive)` since the second integral is `≥ 0`: `physicalPairForce_nonneg`, `setIntegral_nonneg`; integrability hypotheses of BS14 as in BS13).  [~50 lines]
Edges: `t = 0` (both sides `≥ 0`, count `0`); `es = []` (count `0`). -/
theorem bump_sum_identity (δ σ C₀ : ℝ) (ψ : Pos → ℝ) (hψ : EntryBump ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) (hC₀ : 0 < C₀) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (bumpW δ N)^2*(encounterCount es t:ℝ) ≤
        |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| + Cψ*bumpW δ N*blockExterior b es t := by
  sorry

/-! ## Part GB. `capped_bounds` (GB3), the step of the cap induction and the final bound

Notation.  `p = likelihoodScale δ N`, `k = blockBudget b = ⌈Cstar p⌉₊` (so `Cstar p ≤ k < Cstar p + 1`), `W = bumpW`, `H = blockH`, `D = spacingD`, `s = scatterS`, `L = logScale`, `gR = L D`, `λ = localLambda = s²/W²`.
Scales (`D = N^{-1/3}`, `H = N^{-1/6}`, `W = N^{-1/12-δ/100}`, `s² = N^{-1/3-δ}`, `p = N^{1/6-δ/8}`): `s²/(WH) = N^{-1/12-0.99δ}`, `s²/gR = N^{-δ}/L`, `λ = N^{-1/6-0.98δ}`, `kλ ≈ N^{-1.105δ}`, `kλ s/H ≈ N^{-1.6δ}`;
`N^{δ/4} k^{3/2} W s = N^{-0.4475δ}`, `N^{δ/4} k² s² = N^{-δ}` against `pH = N^{-δ/8}`; `kH/W = N^{1/12-0.115δ} ≪ p`.
Route (paper l.1340-1390): the cap induction (`cap_induction`, `cap_all_times`) takes as step the statement `card (activePrefix (es.take l)) ≤ k → card + m₀ ≤ k`; its proof applies every estimate to the truncated block `(b.cut t, es.take l)`
(`t = es[l].time`), where the continuity of `u ↦ mixedImpulse` (starts at `0`, `≤ kH` forces `≤ N^{-γ} k H`) gives `Y ≤ kH` on all of `[0,t]` (`real_bootstrap`), and then `block_entry_count` gives `card ≤ (1+m₀)p + o(p) ≤ (m₀+2)p - m₀`.
-/

/-- Mixed bracket of `mixed_impulse_bound`. -/
noncomputable def mixBracket (δ : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  scatterS δ N ^ 2 / (bumpW δ N * blockH N) + (1 + k * localLambda δ N) * scatterS δ N ^ 2 / groupRadius N +
    localLambda δ N + k * localLambda δ N * scatterS δ N / blockH N

/-- Size of the signed work of a bump or of the score on a capped block. -/
noncomputable def sigBound (δ : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  (N:ℝ) ^ (δ / 4) * (k ^ (3/2:ℝ) * bumpW δ N * scatterS δ N + k ^ 2 * scatterS δ N ^ 2)

/-- Hypotheses on a block with a trace, common to all consumers (those of `capped_bounds`, plus the polynomial bound `block_polynomial_bound`). -/
structure PrefixCtx (δ σ T pad Cdata cdata Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) {N : ℕ}
    (b : PhysicalBlock N) (es : List (GroupEntry N)) : Prop where
  fields : b.δ = δ ∧ b.σ = σ ∧ b.tuning = tuning ∧ b.C₀ = C₀ ∧ b.Cstar = Cstar ∧ b.m₀ = m₀
  data : RepulsiveData T pad Cdata cdata b.f
  good : b.initial ∈ goodInitial δ σ
  time : b.t₀ ∈ Icc 0 T ∧ b.t₀ + b.len ≤ T ∧ 0 ≤ b.len ∧ b.len ≤ blockH N
  poly : ∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖ + ‖(blockPath b u i).2‖ ≤ (N:ℝ)^3
  trace : EntryTraceValid b es
  initCard : ((initialBlockSet b).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N
  groups : ∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀
  balls : ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
    ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3

/-- All the consumer estimates on a capped prefix `(b, es, t)` (constants fixed before `N`).
Correction 2026-12-24 (haikuC48): the bump clause only when all entries are `≤ t` (bumps of later entries are present in `encounterBump … es`); it is used only on the truncated prefix. -/
def PrefixOut (Cext Cwork CM CE : ℝ) (K : ℕ) (ψ : Pos → ℝ) {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) : Prop :=
  blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) ∧
  (∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
    blockH N ≤ Cext*(∫ u in Icc 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
      l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l)) ∧
  (mixedImpulse b es t ≤ blockBudget b*blockH N →
    blockExterior b es t ≤ 2*Cext*blockBudget b*blockH N ∧
    |blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤ Cwork*sigBound b.δ N (blockBudget b) ∧
    mixedImpulse b es t ≤ CM*logScale N^K*(blockBudget b:ℝ)*blockH N*mixBracket b.δ N (blockBudget b) ∧
    ((∀ e ∈ es, e.time ≤ t) →
      |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| ≤ CE*sigBound b.δ N (blockBudget b)))

/-- Copy of `BlocksProofs.block_polynomial_bound` (GB4, proved elsewhere): positions and speeds stay `≤ N³` on a block of length `≤ H` if they are `≤ N` at the start. -/
theorem block_polynomial_bound (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ i, ‖(blockInitial b i).1‖+‖(blockInitial b i).2‖ ≤ N) →
      ∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3 := by
  sorry

/-- (GB3-1) `omitted ⊆ initialBlockSet ⊆ blockActive b es u` (for every `u`, every trace): `i ∈ omitted ⇒ i ∈ launchGroup i ∩ omitted` (refl), so `i ∈ initialExceptional`; the foldl-union starts at `initialBlockSet`
(`activePrefix_mono` with `xs = []`, or `Finset.subset_union_left`).  Consequence: the ball counts over `i ∉ omitted` give the ball counts over `j ∉ blockActive b es u` that the consumers ask.  [~25 lines] -/
theorem omitted_subset_active (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) :
    b.omitted ⊆ initialBlockSet b ∧ initialBlockSet b ⊆ blockActive b es u := by
  sorry

/-- (GB3-2) Continued packing (input of `mixed_impulse_bound`): under `PrefixCtx`, for `t ∈ [0,len]`: for all `u ∈ [0,t]`, `x`,
`#{j ∉ initialBlockSet b | ‖x - continuedPosition b es u j‖ ≤ 2 gR} ≤ Cocc L³` for `N ≥ N₀` and a constant `Cocc` depending on `Cfar, C₀` only.
Route: `continuedPosition j u` is within `C₀H² + C₀ H u ≤ 2 C₀ H² < gR/10` of the free position `freePosition (blockInitial b) u j` (`j ∉ blockActive u`: `regular_displacement`; `j` entered at `e_j = enterMoment`: actual position at `e_j` is within
`C₀ H e_j` of `x_j(0) + e_j v_j(0)` by the velocity guard, then continued with the initial velocity) and `j ∉ omitted` (`omitted_subset_active`), so a `2 gR`-ball around `x` for the continued array lies in a `10 gR`-ball for the free array: `balls`.  [~70 lines]
Edges: `j` never active (`enterMoment = len`, `continuedPosition = blockPath` up to `len`); `u = len`. -/
theorem continued_packing (δ σ T pad Cdata cdata Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCfar : 0 < Cfar) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) :
    ∃ Cocc : ℝ, 0 < Cocc ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      ∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
        ‖x - continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3 := by
  sorry

/-- (GB3-3) Consumer instantiation (the constant chain; the only place where the quantifier order of the consumers matters).  Fix `Cstar := m₀+2` (any value `≥ m₀+2` is allowed; take `Cstar = m₀+2`).
Order: `Cocc, C_rc, K_rc` from `regular_block_geometry` (`Ca := Cfar`) and `regular_crossing` (independent of `C₀, Cstar`); `C₀, C_v` from `velocity_entry_charge (Cstar, Cfar, m₀)`;
`Cext := max C_rc C_v` (valid for the exterior bound `blockExterior ≤ C_rc (kH+Y)` and the velocity charge), `Cext' := 2 Cext` for `block_absolute_and_score`, `encounter_bump_work_bound` (`CE`) and `mixed_impulse_bound` (`Cwork` = the constant of `block_absolute_and_score`);
`N₀` last.  Inputs derived inside: `RegularOccupation` and the far row from `regular_block_geometry`; the ball count for `j ∉ blockActive u` from `omitted_subset_active`; `continued_packing`; `blockImpulse ≤ Cwork k² W s` from `block_absolute_and_score`
(it needs `blockExterior ≤ 2 Cext k H`, which is the first clause of the `Y ≤ kH` branch).  The statement says: for every capped prefix `(b,es,t)` all estimates hold.  [R: ~110 lines; each consumer is one `obtain`] -/
theorem capped_constants (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (ψ : Pos → ℝ) (hψ : EntryBump ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (Cfar : ℝ) (hCfar : 0 < Cfar) :
    ∃ C₀ Cstar Cext Cwork CM CE : ℝ, ∃ K : ℕ, 0 < C₀ ∧ (m₀:ℝ)+2 ≤ Cstar ∧ 0 < Cext ∧ 0 < Cwork ∧ 0 < CM ∧ 0 < CE ∧
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t := by
  sorry

/-- (GB3-4) Exponents of the mixed bracket: for `γ = δ/2` (any `γ < 0.98 δ` works), `N ≥ N₀`, `Cstar p ≤ k ≤ Cstar p + 1`: `CM L^K · mixBracket δ N k ≤ N^{-γ}`.
Terms: `s²/(WH) = N^{-1/12-0.99δ}`, `(1+kλ) s²/gR ≤ 2 N^{-δ}/L`, `λ = N^{-1/6-0.98δ}`, `kλ s/H ≤ N^{-1.6δ}` times `(Cstar+1)`, all times `L^K ≤ N^{δ/10}` for `N ≥ N₀` (`Real.rpow` identities: `Real.rpow_add`, `Real.rpow_natCast`; `L = log (2N) ≤ N^{ε}`).  [~60 lines] -/
theorem exponent_mixed (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cstar CM : ℝ) (hCs : 0 < Cstar) (hCM : 0 < CM) (K : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ) := by
  sorry

/-- (GB3-5) Exponents of the signed works: there are `γ > 0`, `N₀` with `C * sigBound δ N k ≤ p H N^{-γ}` for `N ≥ N₀`, `Cstar p ≤ k ≤ Cstar p + 1` (computed above: `sigBound ≤ N^{-0.4475δ}` and `N^{-δ}` versus `pH = N^{-δ/8}`, so `γ = δ/4` works).  [~50 lines] -/
theorem exponent_signed (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cstar C : ℝ) (hCs : 0 < Cstar) (hC : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      C*sigBound δ N k ≤ likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  sorry

/-- (GB3-6) The entry-count arithmetic: for a given `γ₁ > 0` and constants `CBE, Cext, CE, m₀` there is `N₀` such that for `N ≥ N₀`, `Cstar p ≤ k ≤ Cstar p + 1`, and reals `Y, Zs, Ex` with
`Y ≤ N^{-γ₁} k H`, `|Zs| ≤ CE sigBound δ N k`, `Ex ≤ 2 Cext k H`:  `CBE m₀ (Y/H + |Zs|/W² + Ex/W) + m₀ ≤ p`.  (`Y/H ≤ N^{-γ₁}(Cstar+1) p`; `sigBound/W² ≤ N^{δ/4}(k^{3/2} s/W + k² s²/W²) = N^{1/6-0.43δ} + N^{1/6-0.98δ}`; `kH/W = N^{1/12-0.115δ}`; all `o(p)`; and `m₀ ≤ p/4`.)  [~60 lines] -/
theorem exponent_entries (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cstar CBE Cext CE : ℝ) (m₀ : ℕ) (γ₁ : ℝ) (hγ₁ : 0 < γ₁)
    (hCs : 0 < Cstar) (hCBE : 0 < CBE) (hext : 0 < Cext) (hCE : 0 < CE) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k Y Zs Ex : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      Y ≤ (N:ℝ)^(-γ₁)*k*blockH N → |Zs| ≤ CE*sigBound δ N k → Ex ≤ 2*Cext*k*blockH N →
      CBE*(m₀:ℝ)*(Y/blockH N+|Zs|/(bumpW δ N)^2+Ex/bumpW δ N)+m₀ ≤ likelihoodScale δ N := by
  sorry

/-- (GB3-7) Real bootstrap (no first hit of `M`): `f` continuous on `[0,t]`, `M > 0`, `θ < 1`, `f 0 ≤ θ M`, and `f u ≤ M → f u ≤ θ M` on `[0,t]` imply `f u ≤ θ M` on `[0,t]`.
Route: if `f u₁ > θ M`, put `c = min (f u₁) ((θ M + M)/2) ∈ (θ M, M)`; `intermediate_value_Icc` on `[0,u₁]` gives `u₂` with `f u₂ = c ≤ M`, so `f u₂ ≤ θ M < c`, contradiction.  [~25 lines] -/
theorem real_bootstrap (f : ℝ → ℝ) (t M θ : ℝ) (hf : ContinuousOn f (Icc 0 t)) (hM : 0 < M) (hθ : θ < 1)
    (h0 : f 0 ≤ θ * M) (hstep : ∀ u ∈ Icc 0 t, f u ≤ M → f u ≤ θ * M) : ∀ u ∈ Icc 0 t, f u ≤ θ * M := by
  sorry

/-- (GB3-8) Continuity of the mixed impulse in the length: `u ↦ mixedImpulse b es u` is continuous on `[0, len]` and `mixedImpulse b es 0 = 0`
(`mixedImpulse b es u = ∫_{Icc 0 u} g`, `g` bounded by `N² q core⁻²` and measurable: `physicalPairForce_measurable`, `measurable_filter_sum`, `blockActive_indicator_measurable`, `integrableOn_of_meas_bdd`; then `intervalIntegral.continuous_primitive`, `Icc` vs `Ioc` null set).  `1 ≤ N`, `0 < σ < 1`.  [~40 lines] -/
theorem mixedImpulse_continuousOn (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (hlen : 0 ≤ b.len) : ContinuousOn (fun u => mixedImpulse b es u) (Icc 0 b.len) ∧ mixedImpulse b es 0 = 0 := by
  sorry

/-- (GB3-9) Truncation facts (library: `EntryTraceValid.cut`, `blockActive_take`, `blockActive_take_end`; sortedness clause of `EntryTraceValid`): for `l < es.length` and `t = es[l].time`:
`t ∈ [0,len]`, `EntryTraceValid (b.cut t) (es.take l)` (`h1` from clause 5 of `EntryTraceValid` at index `l`, `h2` likewise for `drop`, `hC : 0 ≤ C₀ H` assumed, `hcont` from `blockPath_regular`),
`blockActive (b.cut t) (es.take l) u ⊆ activePrefix b (es.take l)` for all `u`, and `= activePrefix b (es.take l)` at `u = t`.  [~55 lines]
Edge: `l = 0` (`es.take 0 = []`, `activePrefix = initialBlockSet`). -/
theorem cut_facts (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (hC : 0 ≤ b.C₀ * blockH N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (l : ℕ) (hl : l < es.length) :
    es[l].time ∈ Icc 0 b.len ∧ EntryTraceValid (b.cut es[l].time) (es.take l) ∧
    (∀ u, blockActive (b.cut es[l].time) (es.take l) u ⊆ activePrefix b (es.take l)) ∧
    blockActive (b.cut es[l].time) (es.take l) es[l].time = activePrefix b (es.take l) := by
  sorry

/-- (GB3-10) `PrefixCtx` passes to the truncated block `b.cut t` (`t ∈ [0,len]`) with the trace `es.take l` valid for it: all other fields are unchanged (`b.cut` only changes `len`), `time` and `poly` restrict to `[0,t]`.  [~25 lines] -/
theorem prefixCtx_cut (δ σ T pad Cdata cdata Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (b : PhysicalBlock N) (es es' : List (GroupEntry N))
    (h : PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es) (t : ℝ) (ht : t ∈ Icc 0 b.len) (hes' : EntryTraceValid (b.cut t) es') :
    PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning (b.cut t) es' := by
  sorry

/-- (GB3-11) The mixed impulse on a truncated prefix is small on all of `[0,t]`: assume `hout` (the output of `capped_constants` for all prefixes of `N`) and `hmix` (GB3-4). Here `(b, es)` is any block with trace and the cap on `[0,t]` (in the induction step it is the truncated pair `(b.cut t, es.take l)`).
Then `mixedImpulse b es u ≤ N^{-γ} k H` for all `u ∈ [0,t]`.  Route: `f u = mixedImpulse b es u` is continuous (GB3-8) with `f 0 = 0`; for `u ∈ [0,t]` with `f u ≤ kH`, apply `hout` to `(b, es, u)` itself (the block `b` is the truncated block; `u ≤ b.len`, and the cap holds on `[0,u] ⊆ [0,t]`) to get
`f u ≤ CM L^K k H mixBracket ≤ N^{-γ} k H` (`hmix`, `k ∈ [Cstar p, Cstar p + 1)` as `b'.Cstar = Cstar`, `⌈·⌉₊` bounds), then `real_bootstrap` with `M = kH`, `θ = N^{-γ} < 1` (`N ≥ 2`).  [~45 lines] -/
theorem mixed_small_on_prefix (δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ψ : Pos → ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1) (hCs : 0 < Cstar) (hγ : 0 < γ) (N₀ : ℕ)
    (hout : ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t)
    (hmix : ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ)) :
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) →
      ∀ u ∈ Icc 0 t, mixedImpulse b es u ≤ (N:ℝ)^(-γ)*blockBudget b*blockH N := by
  sorry

/-- (GB3-12) Part (i) of `capped_bounds` (the induction step), from `hout`, `hmix` and the entry-count arithmetic: for `N ≥ N₁`, a block with `PrefixCtx`, `l < es.length`, `card (activePrefix b (es.take l)) ≤ blockBudget b`:
`card (activePrefix b (es.take l)) + m₀ ≤ blockBudget b`.  Route: `cut_facts` and `prefixCtx_cut` give the truncated prefix `(b', es')` with the cap on `[0,t]` (`blockActive … u ⊆ activePrefix`, card monotone) and `blockActive b' es' t = activePrefix b (es.take l)`;
`mixed_small_on_prefix` gives `Y := mixedImpulse b' es' t ≤ N^{-γ} k H ≤ kH`, so the `Y ≤ kH` branch of `hout` (at `t = b'.len`) gives `blockExterior ≤ 2 Cext k H`, `|Zs| ≤ CE sigBound`, and the velocity charge; `block_entry_count` (`δ σ Cstar C₀ Cext`, `ψ`, applied to `b'`, `es'`, `t`; its hypothesis
`blockExterior ≤ Cext (kH+Y)` is the first clause of `hout`) gives `card ≤ (1+m₀)p + CBE m₀ (Y/H + |Zs|/W² + Ex/W)`; `exponent_entries` turns this into `card ≤ (1+m₀) p + p - m₀ ≤ (m₀+2) p - m₀ ≤ Cstar p - m₀ ≤ k - m₀` (`Cstar ≥ m₀+2`, `k ≥ Cstar p`); cast to `ℕ`.  [~80 lines] -/
theorem step_part_i (δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hC₀ : 0 < C₀) (hCs : (m₀:ℝ)+2 ≤ Cstar) (hext : 0 < Cext) (hCE : 0 < CE) (hγ : 0 < γ) (N₀ : ℕ)
    (hout : ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t)
    (hmix : ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ)) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es →
      ∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ blockBudget b →
        (activePrefix b (es.take l)).card + m₀ ≤ blockBudget b := by
  sorry

/-- (GB3-13) Part (ii) (final bounds): for `N ≥ N₁`, a block with `PrefixCtx` and the cap on all of `[0,len]`: for all `t ∈ [0,len]`,
`mixedImpulse b es t + |blockSigned b es t (score)| ≤ C p H N^{-γ'}` with `C = Cstar + 1 + Cwork`-type constant and `γ' = min γ γ₂`.  Route: `mixed_small_on_prefix` at `t = b.len` gives `Y(u) ≤ N^{-γ} k H` on `[0,t]` hence `Y ≤ kH`; `hout` at `(b, es, t)`
gives `|signed score| ≤ Cwork sigBound ≤ p H N^{-γ₂}` (`exponent_signed`), and `k H ≤ (Cstar+1) p H`.  [~45 lines] -/
theorem final_part_ii (δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ψ : Pos → ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCs : 0 < Cstar) (hCw : 0 < Cwork) (hγ : 0 < γ) (N₀ : ℕ)
    (hout : ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t)
    (hmix : ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ)) :
    ∃ C γ' : ℝ, 0 < C ∧ 0 < γ' ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es →
      (∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
      ∀ t ∈ Icc 0 b.len, mixedImpulse b es t+|blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤
        C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ') := by
  sorry

/-- (GB3) `capped_bounds` (statement unchanged).  Assembly: `ψ` from `entryBump_exists`; `capped_constants` (with `m₀, Cfar`) gives `C₀, Cstar, Cext, Cwork, CM, CE, K, N₀`; `exponent_mixed` gives `γ` and `N₀'`; `step_part_i` and `final_part_ii` give `N₁, N₂, C, γ'`;
`PrefixCtx` for the given `b`: `fields` and `good, time, trace, initCard, groups, balls` are the hypotheses, `poly` is `block_polynomial_bound` (needs `‖blockInitial‖ ≤ N`, given); part (i) is `step_part_i`, part (ii) is `final_part_ii`.
Output `∃ C γ C₀ Cstar` (with `0 < C`, `0 < γ`, `0 < C₀`, `m₀+2 ≤ Cstar`).  [~50 lines] -/
theorem capped_bounds (δ σ T pad Cdata cdata B : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (Cfar : ℝ) (hCfar : 0 < Cfar) :
    ∃ C γ C₀ Cstar : ℝ, 0 < C ∧ 0 < γ ∧ 0 < C₀ ∧ (m₀:ℝ)+2 ≤ Cstar ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.f = f → b.tuning = tuning → b.C₀ = C₀ → b.Cstar = Cstar → b.m₀ = m₀ →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
      ((initialBlockSet b).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N →
      (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
      (∀ i, ‖(blockInitial b i).1‖+‖(blockInitial b i).2‖ ≤ N) →
      (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
         ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
      ∀ es, EntryTraceValid b es →
        (∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ blockBudget b →
          (activePrefix b (es.take l)).card+m₀ ≤ blockBudget b) ∧
        ((∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
          ∀ t ∈ Icc 0 b.len, mixedImpulse b es t+|blockSigned b es t (fun u => score f (b.t₀+u))| ≤
            C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)) := by
  sorry

/-! ## Part LW. `block_work_comparison` (LW2), corrected statement and split

Notation.  Block time `u ∈ [0,len]`, absolute time `t = t₀+u`; `B u = blockActive b es u`; `k = blockBudget b`; `Y = mixedImpulse b es len`; a step `ab = (a, a₂)` of `β` with block-time interval `[a - t₀, a₂ - t₀]`;
`𝓛 = largeLabels` and `comp i = componentLabels` of the step (fixed along the step); `d = stepSide = c₀ D`, `gR = L D`; `F_ij = physicalPairForce`, `P_ij = ⟨q coreForce(x_ij), score z_i - score z_j⟩`.
Pointwise in time, `largeSlice` (pairs `i<j` in the same large component, cutoff force `nearForce`) and `signedSlice` (pairs in `B`, `coreForce`) differ by pairs of the following kinds only (paper l.1390-1422):
(far) `‖x_ij‖ ≥ d`, `|P| ≤ F ‖Δscore‖ ≤ C F` and `F ≤ q d⁻² = D/c₀²`, at most `(Csize p + k)²` pairs; (mixed) one label in `B`, one outside, distance `< d ≤ gR`: `|P| ≤ C F`, bounded by the integrand of `mixedImpulse`;
(small) near pairs in `B` whose component is small (`‖x_ij‖ < d` implies the same component, `near_same_component`; the cutoff `χ(‖x‖/R) = 1` since `d < R`): `small_component_work`; (cross) near pairs outside `B`, different launch groups, `i ∈ 𝓛`: `regularCrossWork`;
(group) near pairs outside `B` in one launch group `J`, `i ∈ 𝓛`: projected virial inside `J` with exterior `E_J ≤ ∑_{i∈J} regularCrossImpulse + mixed + far`.
-/

/-- Hypotheses of the corrected `block_work_comparison` (for a fixed block `b` with initial array `Z`, steps `β`). -/
structure LWCtx (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) {N : ℕ}
    (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) : Prop where
  n2 : 2 ≤ N
  data : RepulsiveData T pad Cdata cdata f
  fields : b.δ = δ ∧ b.σ = σ ∧ b.f = f ∧ b.tuning = tuning ∧ b.C₀ = C₀ ∧ b.Cstar = Cstar ∧ b.m₀ = m₀
  good : b.initial ∈ goodInitial δ σ
  time : b.t₀ ∈ Icc 0 T ∧ b.t₀ + b.len ≤ T ∧ 0 ≤ b.len ∧ b.len ≤ blockH N
  steps : β ≠ [] ∧ β.IsChain (fun p q => p.2 = q.1) ∧ (β.head?.getD (0,0)).1 = b.t₀ ∧ (β.getLast?.getD (0,0)).2 = b.t₀+b.len ∧
    ∀ ab ∈ β, ab ∈ shortIntervals tuning N (b.t₀+b.len)
  trace : EntryTraceValid b es
  cap : ∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b
  size : ∀ ab ∈ β, ((largeLabels tuning (fun u => particleFlow δ σ u b.initial) ab.1 ab.2).card:ℝ) ≤ Csize*likelihoodScale δ N
  groups : ∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀
  balls : ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
    ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3

/-- Large labels and large-component partners of a step. -/
noncomputable def stepL (b : PhysicalBlock N) (ab : ℝ × ℝ) : Finset (Fin N) :=
  largeLabels b.tuning (fun u => particleFlow b.δ b.σ u b.initial) ab.1 ab.2

noncomputable def stepComp (b : PhysicalBlock N) (ab : ℝ × ℝ) (i : Fin N) : Finset (Fin N) :=
  componentLabels (fun u => particleFlow b.δ b.σ u b.initial) ab.1 ab.2 (stepSide b.tuning N) i

/-- Time slice (absolute time `t`) of the integrand of `largeStepWork` on the step `ab`. -/
noncomputable def largeSlice (χ : ℝ → ℝ) (b : PhysicalBlock N) (ab : ℝ × ℝ) (t : ℝ) : ℝ :=
  charge N * ∑ i ∈ stepL b ab, ∑ j ∈ (stepComp b ab i).filter (fun j => i < j),
    pairScore b.f (nearForce χ b.δ b.σ N) t (particleFlow b.δ b.σ t b.initial i) (particleFlow b.δ b.σ t b.initial j)

/-- Time slice (block time `u`) of the integrand of `blockSigned b es · (score)`. -/
noncomputable def signedSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
    inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
      (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))

/-- Absolute work of the pair `(i,j)` at block time `u`. -/
noncomputable def pairAbs (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : ℝ :=
  |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
    (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))|

/-- Far pairs among `𝓛 ∪ B`. -/
noncomputable def farSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ stepL b ab ∪ blockActive b es u, ∑ j ∈ (stepL b ab ∪ blockActive b es u).filter (fun j => i < j),
    if stepSide b.tuning N ≤ pairDist (blockPath b u) i j then
      physicalPairForce b.δ b.σ (blockPath b u) i j *
        ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ else 0

/-- Integrand of `mixedImpulse`. -/
noncomputable def mixedSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
    physicalPairForce b.δ b.σ (blockPath b u) i j

/-- Near pairs of `B` outside the large components. -/
noncomputable def smallSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u \ stepL b ab, ∑ j ∈ (stepComp b ab i).filter (fun j => i < j), pairAbs b u i j

/-- Cross-group pairs outside `B` with `i ∈ 𝓛` (the integrand of `regularCrossWork`, summed over `i ∈ 𝓛`). -/
noncomputable def crossSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ stepL b ab, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
      pairDist (blockPath b u) i j ≤ groupRadius N), pairAbs b u i j

/-- Same-group pairs outside `B` with `i ∈ 𝓛`. -/
noncomputable def groupSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ stepL b ab, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ (launchGroup b.δ (blockInitial b) i).erase i, pairAbs b u i j

/-- (LW2-1) Unfolding: `largeStepWork χ ⟨δ,σ,tuning,f,φ,Z,a,a₂⟩ = ∫_{Icc a a₂} largeSlice χ b (a,a₂) t dt` for a block with `b.initial = Z`, etc. (`integral_const_mul`; `physical s t = particleFlow δ σ t Z`).  [~10 lines] -/
theorem largeStepWork_eq (χ : ℝ → ℝ) (b : PhysicalBlock N) (φ : ℝ → ℝ → Phase → Phase) (a a₂ : ℝ) :
    largeStepWork χ (⟨b.δ,b.σ,b.tuning,b.f,φ,b.initial,a,a₂⟩ : PhysicalStep N) = ∫ t in Icc a a₂, largeSlice χ b (a,a₂) t := by
  sorry

/-- (LW2-2) Near pairs are in the same component: if `t ∈ Icc a a₂`, `0 < d`, `‖(γ t i).1 - (γ t j).1‖ ≤ d` then `sameComponent γ a a₂ d i j`.
Route: coordinatewise `|x_k - y_k| ≤ ‖x-y‖ ≤ d`, so `floorCell d x` and `floorCell d y` differ by at most `1` in each coordinate, their closed cubes meet (`mem_closedCube_floorCell`), both are used (`touchesCube` at time `t`);
chain `inl i – inr c – inr c' – inl j` in `stepEdge`.  [~50 lines] -/
theorem near_same_component (γ : ℝ → Config N) (a a₂ d : ℝ) (hd : 0 < d) (t : ℝ) (ht : t ∈ Icc a a₂) (i j : Fin N)
    (h : ‖(γ t i).1 - (γ t j).1‖ ≤ d) : sameComponent γ a a₂ d i j := by
  sorry

/-- (LW2-3) Block form of both sums over a chain of steps (`β` consecutive, from `t₀` to `t₀+len`): `∑_{ab∈β} largeStepWork … = ∑_{ab∈β} ∫_{Icc (ab.1-t₀) (ab.2-t₀)} largeSlice χ b ab (t₀+u) du` (translation of the integration variable,
`integral_comp_add_left`-type lemma for `Icc`) and `blockSigned b es len (score) = ∑_{ab∈β} ∫_{Icc (ab.1-t₀) (ab.2-t₀)} signedSlice b es u du` (the intervals cover `[0,len]` and overlap only at endpoints: `intervalIntegral.sum_integral_adjacent_intervals`
for the chain, `Icc` vs `Ioc` a.e. equal).  Integrability of both slices: bounded by `N² q core⁻² C` and measurable (`physicalPairForce_measurable`, `blockActive_indicator_measurable`, continuity of `score` in `(t,z)` from `RepulsiveData`).  [~70 lines] -/
theorem work_block_form (χ : ℝ → ℝ) (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1) :
    (β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,b.initial,ab.1,ab.2⟩ : PhysicalStep N))).sum =
        (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), largeSlice χ b ab (b.t₀+u))).sum ∧
      blockSigned b es b.len (fun u => score f (b.t₀+u)) =
        (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), signedSlice b es u)).sum := by
  sorry

/-- (LW2-4) Step facts: `ab.1 ≤ ab.2`, `ab.2 - ab.1 ≤ stepLength tuning N`, `0 ≤ ab.1 - t₀`, `ab.2 - t₀ ≤ len` for `ab ∈ β` (`shortIntervals` is `(min t (j L), min t ((j+1) L))`, `t = t₀+len`, `β` chain from `t₀`);
`∑_{ab∈β} (ab.2 - ab.1) = len` (telescoping along the chain); `β.length ≤ len/stepLength + 1` (all steps but the last have length exactly `stepLength`: consecutive entries of `shortIntervals` with `min t ((j+1)L) = (j+1)L`); and `stepLength = c₁ c₀ D`.  [~60 lines]
Edge: `len = 0` (`β` is one degenerate step `(t₀,t₀)` or empty intervals: both sums are `0`). -/
theorem steps_facts (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) :
    (∀ ab ∈ β, ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ stepLength tuning N ∧ 0 ≤ ab.1 - b.t₀ ∧ ab.2 - b.t₀ ≤ b.len) ∧
    (β.map (fun ab => ab.2 - ab.1)).sum = b.len ∧ (β.length:ℝ) ≤ b.len/stepLength tuning N + 1 := by
  sorry

/-- (LW2-5) One pair: there is `Cs` (depending on the data only) with, for every pair of distinct labels at block time `u` of a block with `RepulsiveData`, `b.σ ∈ (0,1)`, `N ≥ 1`,
(a) `pairAbs b u i j ≤ Cs * physicalPairForce b.δ b.σ (blockPath b u) i j`, (b) `pairAbs b u i j ≤ Cs * (scatterS² + F_ij * pairSpeed (blockPath b u) i j)`, (c) `F_ij * pairDist ≤ scatterS²`.
Route: `|⟨v, w⟩| ≤ ‖v‖‖w‖`, `‖score z - score z'‖ ≤ Cs min 1 (‖Δx‖+‖Δv‖)` (`score_difference_bound`, RC4: `field_score_derivatives` `j = 0, 1`, mean value), `F = q‖coreForce‖`, and for `r = ‖x‖`: `r ≥ ε`: `‖coreForce‖ ≤ r⁻²`, so `F r ≤ q/ε = s²`; `r < ε`: `‖coreForce‖ ≤ r^{-σ} ε^{σ-2}`-type bound from `coreForce` (σ ≤ 1), `F r ≤ q/ε`.
Here `s² = q/ε` (`scatterS` is `√(q/ε)`: `Real.sq_sqrt`).  [~60 lines] -/
theorem pair_abs_facts (T pad Cdata cdata : ℝ) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (b : PhysicalBlock N), RepulsiveData T pad Cdata cdata b.f → 0 < b.σ → b.σ < 1 →
      ∀ u : ℝ, b.t₀ + u ∈ paddedWindow T pad → ∀ i j : Fin N,
        pairAbs b u i j ≤ Cs * physicalPairForce b.δ b.σ (blockPath b u) i j ∧
        pairAbs b u i j ≤ Cs * ((scatterS b.δ N)^2 + physicalPairForce b.δ b.σ (blockPath b u) i j * pairSpeed (blockPath b u) i j) ∧
        physicalPairForce b.δ b.σ (blockPath b u) i j * pairDist (blockPath b u) i j ≤ (scatterS b.δ N)^2 := by
  sorry

/-- (LW2-6) (CORRECTED 2026-12-24, found by W1: `stepSide ≤ radiusR` is a hypothesis, since `b.δ` is arbitrary and `N₀` cannot depend on it.) Pointwise decomposition (pure bookkeeping of finite sums, no estimates): for `N ≥ N₀` (so that `d = c₀ D ≤ gR` and `d < R = radiusR`, hence `nearForce x = coreForce x` for `‖x‖ ≤ d`), `u ∈ [ab.1-t₀, ab.2-t₀] ∩ [0,len]`:
`|largeSlice χ b ab (t₀+u) - signedSlice b es u| ≤ 2 farSlice + Cs mixedSlice + smallSlice + crossSlice + groupSlice`, `Cs` of LW2-5 (a).
Route: write both slices as sums over the ordered pairs `i<j` of `Pl = {i ∈ 𝓛, j ∈ comp i}` and `Pb = {i,j ∈ B}`; `Pl ∩ Pb` far pairs: `|P(near) - P(core)| ≤ 2 F‖Δscore‖` and near pairs cancel; `Pl \ Pb`: far -> farSlice, one label in `B` -> mixed (`dist < d ≤ gR`, `|P| ≤ F‖Δ‖ ≤ Cs F`),
both outside `B` and near: `i ∈ 𝓛 \ B`, then `j` in another launch group (crossSlice) or the same (groupSlice, `j ≠ i`); `Pb \ Pl`: far -> farSlice, near -> `j ∈ comp i` (LW2-2) and `i ∉ 𝓛` (else `(i,j) ∈ Pl`) -> smallSlice.  `|near x| ≤ |core x|` as `χ ∈ [0,1]`.  [R: ~110 lines] -/
theorem slice_decomposition (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)), b.tuning = tuning → RepulsiveData T pad Cdata cdata b.f →
      stepSide b.tuning N ≤ radiusR b.δ N → 0 < b.σ → b.σ < 1 → b.initial ∈ goodInitial b.δ b.σ → ∀ ab : ℝ × ℝ, ∀ u ∈ Icc (ab.1 - b.t₀) (ab.2 - b.t₀), b.t₀ + u ∈ paddedWindow T pad → ab.1 ≤ ab.2 →
        |largeSlice χ b ab (b.t₀+u) - signedSlice b es u| ≤
          2 * farSlice b es ab u + Cs * mixedSlice b es u + smallSlice b es ab u + crossSlice b es ab u + groupSlice b es ab u := by
  sorry

/-- (LW2-7) Far pairs: on a step of block-time length `ℓ = ab.2 - ab.1`, with `|𝓛| ≤ Csize p` and `|B u| ≤ k` (so `|𝓛 ∪ B| ≤ Csize p + k ≤ (Csize/Cstar + 1) k`):
`∫_{step} farSlice ≤ C k² D ℓ` (`farSlice ≤ |S|² · q d⁻² · Cs`; `q d⁻² = D/c₀²` since `q = N^{-1}`, `D² = N^{-2/3}`; `F = q‖coreForce‖ = q ‖x‖⁻² ≤ q d⁻²` for `‖x‖ ≥ d ≥ core` by the outer formula of `coreForce` (`coulombKernel 1 x = x/‖x‖³`); `‖Δscore‖ ≤ Cs`).  [~45 lines]
Edge: `ℓ = 0`; `Csize p < 1` is impossible only if `k ≥ 1`: use `k ≥ Cstar p`, `p ≥ 1`. -/
theorem far_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hsize : 0 < Csize) (hCs : 0 < Cstar) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es → ∀ ab ∈ β,
        ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), farSlice b es ab u ≤ C*(blockBudget b:ℝ)^2*spacingD N*(ab.2-ab.1) := by
  sorry

/-- (LW2-8) Mixed pairs: `∑_{ab∈β} ∫_{step} mixedSlice ≤ mixedImpulse b es len` (the steps cover `[0,len]` with null overlaps, `mixedSlice ≥ 0`; use LW2-3 for the covering, integrability as in GB3-8).  [~30 lines] -/
theorem mixed_sum (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1) :
    (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), mixedSlice b es u)).sum ≤ mixedImpulse b es b.len := by
  sorry

/-- (LW2-9) Components that meet `B`: for a step `ab ∈ β` and `u` in it, the sets `stepComp b ab i`, `i ∈ B u \ 𝓛`, are small (`card ≤ tuning.sizeC L`: not large means `componentSize ≤ sizeC L`, and `card labels ≤ componentSize`),
pairwise disjoint or equal (`sameComponent_equiv`), and there are at most `k` distinct ones (each contains a label of `B (ab.2 - t₀) ⊇ B u`, `card ≤ k`).  Precisely: there is a finset `Js : Finset (Finset (Fin N))` with `Js.card ≤ blockBudget b`, every `J ∈ Js` small, and
`∀ u ∈ step, smallSlice b es ab u ≤ ∑_{J ∈ Js} ∑_{j ∈ J} ∑_{i ∈ J, i<j} pairAbs b u i j`.  [~50 lines] -/
theorem small_components (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (ab : ℝ × ℝ) (hab : ab ∈ β) :
    ∃ Js : Finset (Finset (Fin N)), Js.card ≤ blockBudget b ∧ (∀ J ∈ Js, 1 ≤ J.card ∧ (J.card:ℝ) ≤ tuning.sizeC * logScale N) ∧
      ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), smallSlice b es ab u ≤ ∑ J ∈ Js, ∑ j ∈ J, ∑ i ∈ J.filter (fun i => i < j), pairAbs b u i j := by
  sorry

/-- (LW2-10) Small components: `∫_{step} smallSlice ≤ C L³ k (s² + s D)`.  Route: LW2-9; for each `J ∈ Js`: exterior `physicalExterior (fun _ => J) a a₂ ≤ Cext |J| D` (`j ∉ J` is at distance `≥ d` along the step by LW2-2 contrapositive, so the exterior is
`≤ |J| · far-row · ℓ`, `far-row ≤ Cfar'`: input `hfar` from `regular_block_geometry`, `ℓ ≤ stepLength ≤ D`), `StepRest.small_component_work` (`k₀ = sizeC`) for `∫ ∑ F (s + v)`, and LW2-5 (b): `pairAbs ≤ Cs (s² + F v) ≤ Cs (s² + F (s+v))`;
so `∫ ∑_{pairs of J} pairAbs ≤ Cs (|J|² s² ℓ + C L³ (s²+sD))`.  Sum over `≤ k` components.  `hfar` is the far-row clause of `regular_block_geometry` (constant `Cfarrow`).  [~90 lines] -/
theorem small_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) →
      ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), smallSlice b es ab u ≤
        C*(logScale N)^3*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N) := by
  sorry

/-- (LW2-11) Cross-group pairs: `∫_{step} crossSlice ≤ |𝓛| · sup_i regularCrossWork b es (ab.1-t₀) (ab.2-t₀) i ≤ Csize p Ccr L^K s² (1 + ℓ/gR)`, from the input
`hcross: ∀ a v ∈ [0,len], a ≤ v, ∀ i, regularCrossWork b es a v i ≤ Ccr L^K s² (1 + (v-a)/gR)` (second clause of `regular_crossing`), `crossSlice` is the integrand of `regularCrossWork` summed over `i ∈ 𝓛`
(definition-chasing: `if i ∈ B then 0 else ∑_{j ∉ B, ¬same group, dist ≤ gR} |P_ij|`, `|P_ij| = pairAbs`), integrability of each term as in GB3-8, `|𝓛| ≤ Csize p`.  [~40 lines] -/
theorem cross_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Ccr : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1)
    (hcross : ∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
      regularCrossWork b es a v i ≤ Ccr*logScale N^K*(scatterS δ N)^2*(1+(v-a)/groupRadius N)) :
    ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), crossSlice b es ab u ≤
      Csize*likelihoodScale δ N*(Ccr*logScale N^K*(scatterS δ N)^2*(1+(ab.2-ab.1)/groupRadius N)) := by
  sorry

/-- (LW2-12) A launch group outside `B` on a window: if `J = launchGroup (blockInitial b) i` has `J ∩ B u = ∅` for `u ∈ [a,c] ⊆ [0,len]`, `c - a ≤ D`, `1 ≤ |J| ≤ m₀`, then
`∫_{[a,c]} ∑_{j ∈ J} ∑_{i ∈ J, i<j} pairAbs b u i j ≤ C (m₀² s² (c-a) + s (m₀³ s + m₀ E_J))`, `E_J = physicalExterior b.δ b.σ (blockPath b) (fun _ => J) a c`.
Route: LW2-5 (b) for `pairAbs ≤ Cs (s² + F v)`, `F v ≤ s F (1 + v/s)`, `projected_virial` for the weighted work of the fixed set `J` (`entry ≡ a` on `J`, `b+1` outside, as in the proof of `StepRest.small_component_work`): `∫ F(1+v/s) ≤ C(m₀³ s + m₀ E_J)`.
(`projected_virial` needs `Z ∈ goodInitial`; times: `particleFlow b.δ b.σ (b.t₀+u) b.initial`.)  [~70 lines] -/
theorem group_window (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (b : PhysicalBlock N), b.δ = δ → b.σ = σ → RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ →
      b.t₀ ∈ Icc 0 T → b.t₀ + b.len ≤ T → ∀ (J : Finset (Fin N)), 1 ≤ J.card → J.card ≤ m₀ → ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ b.len →
        ∫ u in Icc a c, ∑ j ∈ J, ∑ i ∈ J.filter (fun i => i < j), pairAbs b u i j ≤
          C*((m₀:ℝ)^2*(scatterS δ N)^2*(c-a)+scatterS δ N*((m₀:ℝ)^3*scatterS δ N+m₀*
            physicalExterior δ σ (blockPath b) (fun _ => J) a c)) := by
  sorry

/-- (LW2-13) (CORRECTED 2026-12-24, found by W1: hypothesis `stepSide ≤ groupRadius`.) Exterior of a group outside `B`: let `J = launchGroup i` with `J ∩ B u = ∅` on `[a,c]` (`c - a ≤ D`). Then
`E_J(a,c) ≤ ∑_{i'∈J} regularCrossImpulse b es a c i' + ∫_{[a,c]} ∑_{i'∈J} ∑_{l ∈ B u, pairDist ≤ gR} F_{i'l} + |J| Cfarrow (c-a)`.
Route: split `l ∉ J` into `l ∈ B u` (distance `≤ gR`: mixed pair, `≥ gR`: far), `l ∉ B u` (different launch group since `J` is a whole group; distance `≤ gR`: `regularCrossImpulse` integrand for `i' ∈ J ∉ B`; `> gR ≥ d`: far row), far row hypothesis, linearity of the integral.  [~60 lines] -/
theorem group_exterior (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1)
    (hd : stepSide tuning N ≤ groupRadius N)
    (hfar : ∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow)
    (i : Fin N) (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ b.len) (hJ : ∀ u ∈ Icc a c, Disjoint (launchGroup δ (blockInitial b) i) (blockActive b es u)) :
    physicalExterior δ σ (blockPath b) (fun _ => launchGroup δ (blockInitial b) i) a c ≤
      ∑ i' ∈ launchGroup δ (blockInitial b) i, regularCrossImpulse b es a c i' +
      (∫ u in Icc a c, ∑ i' ∈ launchGroup δ (blockInitial b) i, ∑ l ∈ blockActive b es u,
        if pairDist (blockPath b u) i' l ≤ groupRadius N then physicalPairForce δ σ (blockPath b u) i' l else 0) +
      (launchGroup δ (blockInitial b) i).card*Cfarrow*(c-a) := by
  sorry

/-- (LW2-14) (CORRECTED 2026-12-24, found by W1: hypothesis `tuning.Valid`.) Same-group pairs on a step: `∫_{step} groupSlice ≤ Cg L^{K+3} (Csize p)(s² + s D + s³/W) + Cg ∫_{step} mixedSlice`, from the inputs `hcr : regularCrossImpulse b es a v i ≤ Cimp L^K s² (W⁻¹ + (v-a)/gR)` (first clause of `regular_crossing`) and the far row `hfar`.
Route: `groupSlice` sums over `i ∈ 𝓛 \ B u`; group the labels by launch group `J` (`≤ Csize p` groups meet `𝓛`, each counted `≤ m₀` times, `m₀ ≤` group size bound `groups`); on the window `[ab.1-t₀, min(ab.2-t₀, e_J)]` with `e_J` the entry time of `J` (`J ∩ B u = ∅` for `u < e_J`; after `e_J` the term is `0`),
LW2-12 with LW2-13: `s (m₀ E_J) ≤ m₀ s [ ∑ regularCrossImpulse + mixed_J + m₀ Cfarrow ℓ ]`, `regularCrossImpulse ≤ Cimp L^K s² (W⁻¹ + ℓ/gR)`, `s · s²/W = s³/W`, `s ℓ ≤ s D`, `s · mixed_J ≤ mixed_J` (`s ≤ 1`) and `∑_J mixed_J ≤ ∫ mixedSlice` (each mixed pair involves one group outside `B`).  [R: ~110 lines] -/
theorem group_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow Cimp : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) →
      (∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
        regularCrossImpulse b es a v i ≤ Cimp*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+(v-a)/groupRadius N)) →
      ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), groupSlice b es ab u ≤
        Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N) +
        Cg*∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), mixedSlice b es u := by
  sorry

/-- (LW2-15) The inputs from the geometry (consumers): for `N ≥ N₀`, under `LWCtx`: the far row `≤ Cfarrow` (third clause of `regular_block_geometry`, `Ca := Cfar`; all `u ∈ [0,len]`, `t = len`), and with `Cocc := max Cfarrow Cfar ...`
`RegularOccupation b es len Cocc`, the ball count for `j ∉ blockActive`, and then `regular_crossing` (`Cocc`): `regularCrossImpulse ≤ Ccr' L^K s² (W⁻¹ + (v-a)/gR)` and `regularCrossWork ≤ Ccr L^K s² (1 + (v-a)/gR)`,
`blockExterior ≤ C(kH+Y)` is not needed here.  One lemma packaging the library theorems (`regular_block_geometry`, `regular_crossing`) with the ball-count transfer (`omitted_subset_active`).  [~60 lines] -/
theorem lw_consumers (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCfar : 0 < Cfar) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) :
    ∃ Cfarrow Ccr Cimp : ℝ, ∃ K N₀ : ℕ, 0 < Cfarrow ∧ 0 < Ccr ∧ 0 < Cimp ∧ ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) ∧
      (∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
        regularCrossImpulse b es a v i ≤ Cimp*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+(v-a)/groupRadius N) ∧
        regularCrossWork b es a v i ≤ Ccr*logScale N^K*(scatterS δ N)^2*(1+(v-a)/groupRadius N)) := by
  sorry

/-- (LW2-16) Assembly of the per-step bounds into the final bound (real arithmetic).  For the per-step bounds of LW2-7, LW2-10, LW2-11, LW2-14, namely, for a step of length `ℓ`:
`2 Cfar k² D ℓ + Csmall L³ k (s² + sD) + Csize p Ccross L^K s² (1 + ℓ/gR) + Cg L^{K+3} (Csize p)(s² + sD + s³/W)`, plus `(Cs + Cg) Ymix` with `Ymix ≤ Y` (LW2-8 and the mixed terms of LW2-6, LW2-14), the sum over the lengths `ℓs` of the steps is at most
`C L^{K+3} ( Y + k² D H + (H/D) k (s² + sD + s³/W) )`, using `∑ ℓ ≤ H`, `#steps ≤ ∑ℓ/(c₁c₀D) + 1 ≤ (1/(c₁c₀)+1) H/D` (`D ≤ H`, so `1 ≤ H/D`), `p ≤ k/Cstar`, `ℓ ≤ D ≤ gR` so `1 + ℓ/gR ≤ 2` (`L ≥ 1` for `N ≥ 2`), `L ≥ 1`.
Pure bookkeeping (`List.sum_map_le`, `List.sum_map_mul_left`).  [~70 lines] -/
theorem lw_assembly (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cs Cfar Csmall Ccross Cg Csize Cstar c₀ c₁ : ℝ) (K : ℕ)
    (hpos : 0 < Cs ∧ 0 < Cfar ∧ 0 < Csmall ∧ 0 < Ccross ∧ 0 < Cg ∧ 0 < Csize ∧ 0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧ c₁ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (k Y Ymix : ℝ) (ℓs : List ℝ),
      Cstar * likelihoodScale δ N ≤ k → 0 ≤ Ymix → Ymix ≤ Y →
      (∀ x ∈ ℓs, 0 ≤ x ∧ x ≤ c₁*c₀*spacingD N) → ℓs.sum ≤ blockH N → (ℓs.length:ℝ) ≤ ℓs.sum/(c₁*c₀*spacingD N) + 1 →
      (ℓs.map (fun ℓ => 2*(Cfar*k^2*spacingD N*ℓ) + Csmall*(logScale N)^3*k*((scatterS δ N)^2+scatterS δ N*spacingD N) +
        Csize*likelihoodScale δ N*(Ccross*logScale N^K*(scatterS δ N)^2*(1+ℓ/groupRadius N)) +
        Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N))).sum +
        (Cs + Cg) * Ymix ≤
      C*logScale N^(K+3)*(Y+k^2*spacingD N*blockH N+(blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) := by
  sorry

/-- (LW2) `block_work_comparison`, CORRECTED statement (STATEMENT_ISSUES 1-4 in the header): extra hypotheses `t₀ + len ≤ T`, `β.IsChain`, the launch properties `groups`, `balls` (and a given `Cfar`), and the factor `L^K` on the right.
Assembly: `LWCtx` is the packaged hypotheses; `lw_consumers` gives `Cfarrow, Ccr, Cimp, K`; `work_block_form` (LW2-3) and `slice_decomposition` (LW2-6, the integrals of the slices over each step, `Icc`/null set), then `far_bound`, `mixed_sum`, `small_bound`, `cross_bound`, `group_bound`, `steps_facts`, and `lw_assembly`.
Final constants: `C` after `Csize, Cfar, C₀, Cstar, m₀`, `N₀` last.  [~60 lines] -/
theorem block_work_comparison (δ σ T pad Cdata cdata B Csize : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (hsize : 0 < Csize)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (C₀ Cstar : ℝ) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) (Cfar : ℝ) (hCfar : 0 < Cfar) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ →
      ∀ (β : List (ℝ × ℝ)) (t₀ len : ℝ), β ≠ [] → β.IsChain (fun p q => p.2 = q.1) →
      (β.head?.getD (0,0)).1 = t₀ → (β.getLast?.getD (0,0)).2 = t₀+len →
      t₀ ∈ Icc 0 T → t₀+len ≤ T → 0 ≤ len → len ≤ blockH N → (∀ ab ∈ β, ab ∈ shortIntervals tuning N (t₀+len)) →
      ∀ omitted : Finset (Fin N), ∀ es : List (GroupEntry N),
        let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,len,tuning,C₀,Cstar,m₀,omitted⟩
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
        (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
          ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        EntryTraceValid b es → (∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
        (∀ ab ∈ β, ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤ Csize*likelihoodScale δ N) →
        |(β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum -
            blockSigned b es len (fun u => score f (t₀+u))| ≤
          C*(logScale N)^K*(mixedImpulse b es len+(blockBudget b:ℝ)^2*spacingD N*blockH N+
            (blockH N/spacingD N)*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) := by
  sorry

end RepulsiveChaos.BlockTestSplit
