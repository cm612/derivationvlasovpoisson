import RepulsiveChaos.Blocks.Truncate

/-!
# BLOCKS-PROOFS (blueprint): statements only

Lemma statements for the 12 open theorems of `Blocks/{Selection,Rescale,Impulse,Endgame}.lean`.
Every `sorry` is a statement to be proved by a writer (each lemma under 150 proof lines).
Definitions are the library ones.  `_assembly` statements restate the library theorem exactly.
-/

namespace RepulsiveChaos.BlocksProofs

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Hypotheses shared by almost all block lemmas: the block `b` is a genuine physical block of the data. -/
def BlockCtx (δ σ T pad Cdata cdata Cstar C₀ : ℝ) {N : ℕ} (b : PhysicalBlock N) : Prop :=
  b.δ = δ ∧ b.σ = σ ∧ b.Cstar = Cstar ∧ b.C₀ = C₀ ∧ RepulsiveData T pad Cdata cdata b.f ∧
    b.initial ∈ goodInitial δ σ ∧ b.t₀ ∈ Icc 0 T ∧ b.t₀+b.len ≤ T ∧ 0 ≤ b.len ∧ b.len ≤ blockH N

/-- The first conjunct of `EntryTraceValid`: the entries are ordered, disjoint whole groups, each at its first trigger time. -/
def PrefixTrace {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) : Prop :=
  ∀ l : ℕ, ∀ hl : l < es.length,
    let e := es[l]
    let before := activePrefix b (es.take l)
    e.time ∈ Icc 0 b.len ∧ Disjoint before e.labels ∧
    e.labels = launchGroup b.δ (blockInitial b) (causeLabel e.cause) ∧
    entryTriggered b before e.time e.cause ∧
    (∀ j < l, ∀ hj : j < es.length, es[j].time ≤ e.time) ∧
    (∀ v ∈ Ico (if l = 0 then 0 else (es.take l).getLast?.map
      GroupEntry.time |>.getD 0) e.time,
      ∀ cause, ¬ entryTriggered b before v cause)

/-- Time of the last entry of a list (`0` for the empty list). -/
noncomputable def lastEntryTime {N : ℕ} (es : List (GroupEntry N)) : ℝ :=
  (es.getLast?.map GroupEntry.time).getD 0

/-! ## Part EN. `construct_entries` (B4) -/

section PartEN

/-- (EN1) The launch graph is symmetric, so `sameLaunchGroup` is an equivalence relation (`pairDist`, `pairSpeed` are symmetric norms). -/
theorem sameLaunchGroup_equivalence (δ : ℝ) {N : ℕ} (Z : Config N) : Equivalence (sameLaunchGroup δ Z) := by
  sorry

/-- (EN2) Launch groups are equivalence classes; `initialBlockSet` (labels whose group is large or meets `omitted`) is a union of whole groups,
and a label outside it has a group disjoint from it. -/
theorem initialBlockSet_union_of_groups {N : ℕ} (b : PhysicalBlock N) (i j : Fin N)
    (hi : i ∈ initialBlockSet b) (hij : sameLaunchGroup b.δ (blockInitial b) i j) : j ∈ initialBlockSet b := by
  sorry

/-- (EN3) On a good initial configuration the physical path is continuous and satisfies the ODE for every time of the (padded) line:
`blockPath b u = γ (t₀+u)` for the chosen entire trajectory `γ` (unfold `particleFlow`, `dif_pos`). -/
theorem blockPath_regular {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) :
    Continuous (blockPath b) ∧ (∀ u, DistinctPositions (blockPath b u)) ∧
      ∀ u, HasDerivAt (blockPath b) (field b.δ b.σ (blockPath b u)) u := by
  sorry

/-- (EN4) Trigger sets are closed in time (finite union of closed conditions on continuous functions; `j ∉ B` is constant). -/
theorem trigger_set_closed {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (B : Finset (Fin N)) (cause : EntryCause N) : IsClosed {u | entryTriggered b B u cause} := by
  sorry

/-- (EN5) First hit of a closed set. -/
theorem exists_first_hit {S : Set ℝ} (hS : IsClosed S) {a c : ℝ} (h : (S ∩ Icc a c).Nonempty) :
    ∃ u ∈ S ∩ Icc a c, ∀ v ∈ Ico a u, v ∉ S := by
  sorry

/-- (EN6) One step of the recursion: from a valid prefix `es` whose active set is `B`, either there is no trigger on `[lastEntryTime es, len)` (terminal),
or one can append a legal entry (first trigger time over the finitely many causes, ties broken by a fixed order of the causes; its labels are the launch group of the triggered label). -/
theorem extend_trace {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hlen : 0 ≤ b.len)
    (es : List (GroupEntry N)) (h : PrefixTrace b es) :
    (∀ u ∈ Ico (lastEntryTime es) b.len, ∀ cause, ¬ entryTriggered b (activePrefix b es) u cause) ∨
      ∃ e : GroupEntry N, PrefixTrace b (es ++ [e]) := by
  sorry

/-- (EN7) Length: entries are nonempty (contain the triggered label) and pairwise disjoint subsets of `Fin N`. -/
theorem prefixTrace_length_le {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : PrefixTrace b es) :
    es.length ≤ N := by
  sorry

/-- (EN8) A valid prefix with no trigger on `[lastEntryTime es, len)` is a complete `EntryTraceValid` (the guard `‖Δv‖ ≤ C₀H` on `Icc` follows from
`‖Δv‖ < C₀H` on `Ico` and continuity at `len`; between entries use the interval clauses of `PrefixTrace`). -/
theorem entryTraceValid_of_terminal {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hC₀ : 0 < b.C₀) (es : List (GroupEntry N))
    (h : PrefixTrace b es)
    (hterm : ∀ u ∈ Ico (lastEntryTime es) b.len, ∀ cause, ¬ entryTriggered b (activePrefix b es) u cause) :
    EntryTraceValid b es := by
  sorry

/-- (EN9) Times of the entries are nondecreasing, hence `u ↦ blockActive b es u` is monotone and each `{u | i ∈ blockActive b es u}` is an up-set of `ℝ`, hence measurable. -/
theorem blockActive_monotone_measurable {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : PrefixTrace b es) :
    (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧ (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v) := by
  sorry

/-- (EN10) Assembly of `construct_entries` (statement copied): iterate EN6 at most `N` times (EN7), terminal case EN8, EN9. -/
theorem construct_entries_assembly {N : ℕ} (b : PhysicalBlock N)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hC₀ : 0 < b.C₀) (hlen : 0 ≤ b.len)
    (hlen' : b.len ≤ blockH N) :
    ∃ es : List (GroupEntry N), EntryTraceValid b es ∧ es.length ≤ N ∧
      (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧
      (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v) := by
  sorry

end PartEN

/-! ## Part LG. `launch_group_test` (B3) -/

section PartLG

/-- (LG1) Edge probability: the single-mark law has bounded density (`RepulsiveData`, `j = 0`: `f t z ≤ C`), so the phase box of the launch edge has mass `≤ C H³ W⁶`
(volume of the product of two balls of radii `100 H W`, `100 W`). -/
theorem launch_edge_probability (δ T pad Cdata cdata : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ z₀ : Phase,
        (∫⁻ z in {z : Phase | ‖z.1-z₀.1‖ ≤ 100*blockH N*bumpW δ N ∧ ‖z.2-z₀.2‖ ≤ 100*bumpW δ N},
          ENNReal.ofReal (f t z)) ≤ ENNReal.ofReal (C*(blockH N)^3*(bumpW δ N)^6) := by
  sorry

/-- (LG2) Connected sets: a fixed set `S` of `n ≥ 1` labels that is connected by launch edges inside `S` has probability `≤ n^(n-1) (C H³ W⁶)^(n-1)`
(union over parent functions `S \ {root} → S`, i.e. over at most `n^(n-1)` rooted trees, then condition along the tree from the leaves using LG1 and independence of the marks). -/
theorem connected_set_probability (δ T pad Cdata cdata : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ S : Finset (Fin N), 1 ≤ S.card →
        productLaw f t N {Z : Config N | ∀ i ∈ S, ∀ j ∈ S,
            Relation.ReflTransGen (fun a c => a ∈ S ∧ c ∈ S ∧ launchGroupEdge δ Z a c) i j} ≤
          ENNReal.ofReal ((S.card:ℝ)^(S.card-1)*(C*(blockH N)^3*(bumpW δ N)^6)^(S.card-1)) := by
  sorry

/-- (LG3) Labels in large groups (forest of large launch groups): choose `m₀ > 1 + 1/(0.06 δ)` (depends on `δ` only); each launch edge costs `N·H³W⁶ = N^{-0.06δ}`,
a group of `n > m₀` labels needs `n-1` edges but only `1` factor `N` for its root count: `P(#{labels in groups of size > m₀} ≥ p) ≤ exp(-(a+1) p)` for `N ≥ N₀(a)`
(union over unions of connected sets, `choose N n ≤ N^n/n!`, LG2).  The statement is for the product law at ANY fixed time `t ∈ [0,T]`. [R: ~150, split counting/summation] -/
theorem large_group_tail (δ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T,
        productLaw f t N {Z : Config N | likelihoodScale δ N <
          ((Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card)).card:ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale δ N)) := by
  sorry

/-- (LG4) Tails of the cap `‖Z_i‖ ≤ N`: exponential moments of `f t` (`density_derivatives`, `j = 0`). -/
theorem phase_cap_tail (δ T pad Cdata cdata : ℝ) (hδ : 0 ≤ δ) :
    ∀ a : ℝ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T,
        productLaw f t N {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} ≤
          ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
  sorry

/-- (LG5) Grid reduction (deterministic): if `‖Z_i‖+‖v_i‖ ≤ N` for all `i`, the count of labels with `‖freePosition Z u i - x‖ ≤ 10 gR` at an ARBITRARY `(u,x)` with `u ∈ [0,H]`
is at most the count with `‖freePosition Z u' i - x'‖ ≤ 11 gR` at a point `(u',x')` of the grid `u' ∈ (gR/(2N)) ℤ ∩ [0,H]`, `x' ∈ (gR/(2N)) ℤ³ ∩ [-3N², 3N²]³`; the grid has `≤ N^C` points. -/
theorem ball_grid_reduction {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (hZ : ∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) (δ : ℝ) :
    ∃ G : Finset (ℝ × Pos), (G.card:ℝ) ≤ (N:ℝ)^20 ∧ ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ∃ g ∈ G, g.1 ∈ Icc 0 (blockH N) ∧
      ∀ S : Finset (Fin N), (∀ i ∈ S, ‖freePosition Z u i-x‖ ≤ 10*groupRadius N) →
        ∀ i ∈ S, ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N := by
  sorry

/-- (LG6) Disjoint batches in one ball (probability): for a fixed `(u,x)`, the probability (product law at time `t₀`, bounded density of the FREE position, `∫ f(x-uv, v) dv ≤ C` by the exponential moment) that
there are `≥ m` pairwise disjoint sets of `K L³` labels all within `11 gR` of `x` is `≤ (C' L³/ K L³ ... )`: precisely `≤ (N^{-A})^m` for `K ≥ K(A)`, `N ≥ N₀`
(a fixed set of `K L³` labels lies in the ball with probability `≤ (C L³/N)^{K L³}`, number of sets `≤ N^{K L³}/(K L³)!`).  [R] -/
theorem ball_batch_tail (δ T pad Cdata cdata : ℝ) (A : ℝ) :
    ∃ K : ℕ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ∀ m : ℕ,
        productLaw f t N {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
            (∀ S ∈ batches, S.card = K*⌈logScale N^3⌉₊ ∧ ∀ i ∈ S, ‖freePosition Z u i-x‖ ≤ 11*groupRadius N) ∧
            (batches : Set (Finset (Fin N))).PairwiseDisjoint id} ≤
          ENNReal.ofReal ((N:ℝ)^(-A*m)) := by
  sorry

/-- (LG7) Selection of the omitted set (deterministic, greedy): take a MAXIMAL family `𝓕` of pairwise disjoint heavy batches (a batch is a set of `K` labels inside one grid ball); `omitted := ⋃ 𝓕`.
If fewer than `m` disjoint batches exist then `|𝓕| < m`, so `omitted.card ≤ m K`; by maximality every grid ball contains fewer than `K` labels outside `omitted`.
With `K = K₀ ⌈L³⌉`, `m = ⌈p/(2K)⌉`: `omitted.card ≤ p` for `N ≥ N₀`.  LG6 summed over the `≤ N^{20}` grid points (`N^{20} N^{-A m} ≤ e^{-(a+1)p}` for `A` large) gives the probability. -/
theorem heavy_batches_omit {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (G : Finset (ℝ × Pos)) (K m : ℕ) (hK : 1 ≤ K)
    (hfew : ¬ ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
      (∀ S ∈ batches, S.card = K ∧ ∃ g ∈ G, ∀ i ∈ S, ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N) ∧
      (batches : Set (Finset (Fin N))).PairwiseDisjoint id) :
    ∃ omitted : Finset (Fin N), omitted.card ≤ m*K ∧ ∀ g ∈ G,
      ((Finset.univ.filter (fun i => i ∉ omitted ∧ ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N)).card:ℕ) < K := by
  sorry

/-- (LG8) Assembly of `launch_group_test` (statement copied): `m₀` from LG3; for `a`, good set `G` = complement of LG3 (`a+1`), LG4 (`a+1`), LG6-LG7 summed over the grid (`a+1`); three tails
`≤ 3 exp(-(a+1)p) ≤ exp(-a p)` for `N ≥ N₀`; extend nothing: `initialExceptional ⊆ {large groups} ∪ {groups meeting omitted}`, the second of size `≤ m₀ |omitted|` (groups meeting `omitted` that are not large have `≤ m₀` labels).
`C := K·...` of LG6 (constant `K` in `C (logScale N)^3`, with `⌈logScale N^3⌉ ≤ 2 logScale N^3`). -/
theorem launch_group_test_assembly (δ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ a : ℝ, 1 ≤ a →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t₀ N) G ∧
      ∀ Z ∈ G, ∃ omitted : Finset (Fin N),
        (omitted.card:ℝ) ≤ likelihoodScale δ N ∧
        ((initialExceptional δ Z m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N ∧
        (∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) ∧
        ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos,
          ((Finset.univ.filter (fun i => i ∉ omitted ∧
            ‖freePosition Z u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ C*(logScale N)^3 := by
  sorry

end PartLG

/-! ## Part RG. `regular_block_geometry` (B4) -/

section PartRG

/-- (RG1) Displacement of a regular label (deterministic): if `j ∉ blockActive b es u`, `EntryTraceValid b es`, `0 ≤ u ≤ len`, then `j ∉ blockActive b es s` for `s ≤ u` (monotone), so `‖v_j(s)-v_j(0)‖ ≤ C₀ H`
and `‖x_j(u) - freePosition (blockInitial b) u j‖ = ‖∫_0^u (v_j(s) - v_j(0)) ds‖ ≤ C₀ H u ≤ C₀ H²` (`blockPath_regular`: `HasDerivAt` of the position is the velocity). -/
theorem regular_displacement {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (u : ℝ) (hu : u ∈ Icc 0 b.len) (j : Fin N)
    (hj : j ∉ blockActive b es u) :
    ‖(blockPath b u j).1-freePosition (blockInitial b) u j‖ ≤ b.C₀*blockH N*u := by
  sorry

/-- (RG2) Scales: `H² = D = N^{-1/3}`, `gR = L D`, so `C₀ H² < gR/10` for `N ≥ N₀(C₀)`; also `C₀ H < W/8`, `s²/W ≤ H`, `k q/d² → 0` for `k = ⌈Cstar p⌉`, `d = c₀ D`. -/
theorem block_scale_facts (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (C₀ Cstar c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C₀*(blockH N)^2 < groupRadius N/10 ∧ 8*C₀*blockH N < bumpW δ N ∧
      Cstar*likelihoodScale δ N*charge N/(c₀*spacingD N)^2 ≤ 1 := by
  sorry

/-- (RG3) Occupation from ball counts (deterministic): if all balls of radius `2 gR` contain at most `Cb L³` of the points `y_j`, `j ∈ J`, then for every `x`,
`∑_{j ∈ J} (1+‖x-y_j‖/core)^{-3} ≤ C L⁴`.  Near part: `≤ Cb L³` (weights `≤ 1`); shells `2^m gR ≤ 1`: count `≤ Cb L³ (2^m)³ C` (cover by balls), weight `(core/(2^m gR))³`, sum `≤ C Cb L³ (core/gR)³ L`; beyond: at most `N` labels with weight `(core)³`. -/
theorem occupation_from_ball_counts (δ Cb : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (J : Finset (Fin N)) (y : Fin N → Pos),
      (∀ x : Pos, ((J.filter (fun j => ‖y j-x‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cb*(logScale N)^3) →
      ∀ x : Pos, (∑ j ∈ J, (1+‖x-y j‖/coreRadius δ N)⁻¹^3) ≤ C*(logScale N)^4 := by
  sorry

/-- (RG4) Far force row from ball counts (deterministic): with the same hypothesis, `∑_{j ∈ J, d ≤ ‖x-y_j‖} q ‖coreForce core σ (x-y_j)‖ ≤ C` (dyadic shells `r ∈ [d, 1]`: `q C Cb L³ (r/gR)³/r²`, i.e. `≤ C Cb L³ q r/gR³ ≤ C Cb r`; beyond `1`: `≤ N q`);
the `≤ k` active labels outside `J` contribute `≤ k q/d²`. -/
theorem far_row_from_ball_counts (δ σ Cb c₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (J : Finset (Fin N)) (y : Fin N → Pos),
      (∀ x : Pos, ((J.filter (fun j => ‖y j-x‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cb*(logScale N)^3) →
      ∀ x : Pos, (∑ j ∈ J.filter (fun j => c₀*spacingD N ≤ ‖x-y j‖),
        charge N*‖coreForce (coreRadius δ N) σ (x-y j)‖) ≤ C := by
  sorry

/-- (RG5) Assembly of `regular_block_geometry` (statement copied): free-ball bound on `J := univ \ blockActive b es u` (positions `y_j = x_j(u)` within `C₀ H² < gR/10` of the free ones by RG1, so `2 gR`-balls of the physical array lie in `10 gR`-balls of the free array;
`omitted ⊆ initialBlockSet ⊆ blockActive`), RG3 for occupation (`C` independent of `C₀, Cstar`), RG1+RG2 for the guard, RG4 plus the `≤ k` active labels for the far row (separation `≥ d` between all counted pairs; `k q/d² → 0` by RG2, `N₀` depends on `Cstar`). -/
theorem regular_block_geometry_assembly (δ σ Ca : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCa : 0 < Ca) :
    ∃ C : ℝ, 0 < C ∧ ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
    b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos,
      ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Ca*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      RegularOccupation b es t C ∧
      (∀ u ∈ Icc 0 t, ∀ i ∉ blockActive b es u,
        ‖(blockPath b u i).1-freePosition (blockInitial b) u i‖ ≤
          C₀*(blockH N)^2 ∧ C₀*(blockH N)^2 < groupRadius N/10) ∧
      (∀ u ∈ Icc 0 t, ∀ i,
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤
          pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ C) := by
  sorry

end PartRG

/-! ## Part RC. `regular_crossing` (B5) -/

section PartRC

/-- (RC1) Distinct regular groups that meet have large initial relative speed (deterministic; `N ≥ N₀(C₀)`): if `i, j ∉ blockActive b es u`, `¬ sameLaunchGroup`, `pairDist (blockPath b u) i j ≤ gR`, `0 ≤ u ≤ len`,
then `W < pairSpeed (blockInitial b) i j` and `pairSpeed (blockInitial b) i j/2 ≤ pairSpeed (blockPath b s) i j` for all `s ∈ [0,u]` (guards `C₀H ≪ W`).  Proof: if the speed were `≤ W` then initial distance `≤ gR + W H + 2 C₀ H² < 100 H W`
and speed `≤ 100 W`, i.e. a launch edge. -/
theorem regular_groups_fast (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N' : ℕ, N₀ ≤ N' → ∀ (b : PhysicalBlock N') , b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N' →
    ∀ es, EntryTraceValid b es → ∀ u ∈ Icc 0 b.len, ∀ i j, i ∉ blockActive b es u → j ∉ blockActive b es u →
      ¬ sameLaunchGroup b.δ (blockInitial b) i j → pairDist (blockPath b u) i j ≤ groupRadius N' →
      bumpW δ N' < pairSpeed (blockInitial b) i j ∧
      ∀ s ∈ Icc 0 u, pairSpeed (blockInitial b) i j/2 ≤ pairSpeed (blockPath b s) i j := by
  sorry

/-- (RC2) Monotone projection integral (real analysis): `r : ℝ → Pos` with `HasDerivAt r w u` on `[a,v]`, a unit vector `e` with `⟨w(u), e⟩ ≥ U/2 > 0`; then
`∫_{a}^{v} 1/max(ε, ‖r(u)‖)² du ≤ 8/(ε U)` (the map `u ↦ ⟨r(u),e⟩` is increasing with slope `≥ U/2`, `‖r‖ ≥ |⟨r,e⟩|`, `∫_ℝ ds/max(ε,|s|)² = 4/ε`). -/
theorem projection_dwell_integral (ε U : ℝ) (hε : 0 < ε) (hU : 0 < U) (r w : ℝ → Pos) (e : Pos) (he : ‖e‖ = 1) (a v : ℝ) (hav : a ≤ v)
    (hr : ∀ u ∈ Icc a v, HasDerivAt r (w u) u) (hw : ∀ u ∈ Icc a v, U/2 ≤ inner ℝ (w u) e) :
    (∫ u in Icc a v, 1/(max ε ‖r u‖)^2) ≤ 8/(ε*U) := by
  sorry

/-- (RC3) Count of crossing partners by speed bin (deterministic from the free-ball hypothesis): fix `i` and `a ≤ v ≤ len`, `U > 0`.  The number of labels `j ∉ blockActive b es v`, with initial relative speed in `[U, 2U)` to `i`
whose physical path comes within `gR` of `i`'s on `[a,v]` is `≤ C L³ (1 + (v-a) U/gR)` (slices of free time `gR/(8U)`, regular displacement `C₀H² < gR/10`, `≤ Cb L³` labels per free `10 gR`-ball). -/
theorem crossing_partner_count (δ Cb C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cb*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ i : Fin N, ∀ a v : ℝ, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ U : ℝ, 0 < U →
      ((Finset.univ.filter (fun j => j ∉ blockActive b es v ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
        U ≤ pairSpeed (blockInitial b) i j ∧ pairSpeed (blockInitial b) i j < 2*U ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)).card:ℝ) ≤
        C*(logScale N)^3*(1+(v-a)*U/groupRadius N) := by
  sorry

/-- (RC4) Score difference: `‖score f t z - score f t z'‖ ≤ C min(1, ‖z.1-z'.1‖+‖z.2-z'.2‖)` (`field_score_derivatives`, `j = 0,1`; mean value on the segment). -/
theorem score_difference_bound (T pad Cdata cdata : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase,
      ‖score f t z-score f t z'‖ ≤ C*min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖) := by
  sorry

/-- (RC5) The impulse and work of the crossing pair of `(i,j)` over one pass: with `‖ṙ - w₀‖ ≤ 2C₀H`, RC2 gives `∫ q‖coreForce‖ ≤ 8 q/(core U) = 8 s²/U`, and with RC4 the work `≤ C s² (min(1,U)+gR)/U`.
Statement (deterministic, two paths): `r` is the relative position of the pair with `‖w(u)-w₀‖ ≤ U/4`, `‖w₀‖ ≥ U`; then `∫_{Icc a v} charge N ‖coreForce core σ (r u)‖ ≤ 8 scatterS² /U`. -/
theorem pair_pass_impulse (δ σ : ℝ) {N : ℕ} (hN : 2 ≤ N) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (U : ℝ) (hU : 0 < U) (r w : ℝ → Pos) (w₀ : Pos) (hw₀ : U ≤ ‖w₀‖) (a v : ℝ) (hav : a ≤ v)
    (hr : ∀ u ∈ Icc a v, HasDerivAt r (w u) u) (hw : ∀ u ∈ Icc a v, ‖w u-w₀‖ ≤ U/4) :
    (∫ u in Icc a v, charge N*‖coreForce (coreRadius δ N) σ (r u)‖) ≤ 8*(scatterS δ N)^2/U := by
  sorry

/-- (RC6) Sum over speed bins: `regularCrossImpulse b es a v i ≤ C L^K s² (W⁻¹ + (v-a)/gR)` and `regularCrossWork b es a v i ≤ C L^K s² (1 + (v-a)/gR)`
(bins `U = 2^m W`, `m ≤ 3 log₂ N + 2`; per bin `≤ C L³ (1+(v-a)U/gR) · 8 s²/U`, resp. `· C s² (min(1,U)+gR)/U`; `gR/W ≪ 1`, `H ≪ gR`-ratios as in the md). [R: ~140] -/
theorem crossing_sums (δ σ T pad Cdata cdata Cocc : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
        regularCrossImpulse b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+(v-a)/groupRadius N) ∧
        regularCrossWork b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*(1+(v-a)/groupRadius N) := by
  sorry

/-- (RC7) Exterior bound (deterministic algebra): `blockExterior b es t ≤ C(k H + mixedImpulse)` from (i) the far row `≤ Cocc` for pairs at distance `≥ d` (`N(t) := card (blockActive b es t)` active receivers, time `≤ H`), (ii) pairs `i` active, `j ∉ active` at distance `< d ≤ gR`: contained in `mixedImpulse`,
(iii) pairs `i ∈ finalBlockSet \ blockActive u`, `j ∉ finalBlockSet`: distinct launch groups (groups enter whole), so bounded by `∑_{i ∈ final} regularCrossImpulse b es 0 t i ≤ N(t) C L^K s²(W⁻¹ + H/gR) ≤ N(t) H` for `N ≥ N₀` (`s²/W ≪ H`, `s² H/gR ≪ H`).
Hypothesis: the crossing bound of RC6 at `(a,v) = (0,t)`.  NOTE (tie interface, see md section 0): the statement is in terms of `N(t) = card (blockActive b es t)`, NOT of the budget `k`, and needs no budget hypothesis; the library statement (with `blockBudget b`) follows from `N(t) ≤ blockBudget b`. -/
theorem exterior_from_crossing {N : ℕ} (δ σ C Cocc : ℝ) (K : ℕ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (htl : t ∈ Icc 0 b.len)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hb : b.δ = δ ∧ b.σ = σ) (hlen : b.len ≤ blockH N)
    (hes : EntryTraceValid b es)
    (hcross : ∀ i, regularCrossImpulse b es 0 t i ≤ C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+t/groupRadius N))
    (hfar : ∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤
        pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cocc)
    (hscale : C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+blockH N/groupRadius N) ≤ blockH N)
    (hd : stepSide b.tuning N ≤ groupRadius N) :
    blockExterior b es t ≤ (2*Cocc+2)*(((blockActive b es t).card:ℝ)*blockH N+mixedImpulse b es t) := by
  sorry

/-- (RC8) Assembly of `regular_crossing` (statement copied): RC1-RC3, RC5-RC6 for the two crossing bounds (`C, K` independent of `C₀, Cstar`: only `N₀` depends on them), RC7 for the exterior bound
(`C := max(C_RC6, 2 Cocc + 2)`). -/
theorem regular_crossing_assembly (δ σ T pad Cdata cdata Cocc : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
      RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ →
      b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      RegularOccupation b es t Cocc → (blockActive b es t).card ≤ blockBudget b →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
        stepSide tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cocc) →
      (∀ a v, a ∈ Icc 0 t → v ∈ Icc a t → ∀ i,
        regularCrossImpulse b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          ((bumpW δ N)⁻¹+(v-a)/groupRadius N) ∧
        regularCrossWork b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          (1+(v-a)/groupRadius N)) ∧
      blockExterior b es t ≤ C*(blockBudget b*blockH N+mixedImpulse b es t) := by
  sorry

end PartRC

/-! ## Part RS. `block_rescaling` (B1) -/

section PartRS

/-- (RS1) Force scaling (algebra): if `p.lam = localLambda δ p.N`, `x ≠ 0`, `‖x‖ = core * r`, then `dimForce p r = (core/W²) * charge N * ‖coreForce core σ x‖` with `W = bumpW δ N`
(`coreForce` is `ε^{-2} r^{1-σ}` for `r < 1` and `‖x‖⁻²` for `r ≥ 1`; `lam = s²/W² = q/(core W²)`; `min(r^{1-σ}, r^{-2})` selects the branch).  Also at `x = 0` both sides vanish. -/
theorem dimForce_scaling (δ σ : ℝ) (p : StressParams) (hN : 2 ≤ p.N) (hσ : p.sigma = σ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hlam : p.lam = localLambda δ p.N)
    (x : Pos) :
    dimForce p (‖x‖/coreRadius δ p.N) = (coreRadius δ p.N/(bumpW δ p.N)^2)*charge p.N*‖coreForce (coreRadius δ p.N) σ x‖ := by
  sorry

/-- (RS2) Direction: `coreForce core σ x = ‖coreForce core σ x‖ • ‖x‖⁻¹ • x` for `x ≠ 0` (radial force), so that `dimForce p r • relN` is the scaled physical pair force. -/
theorem coreForce_radial (δ σ : ℝ) (N : ℕ) (x : Pos) (hx : x ≠ 0) :
    coreForce (coreRadius δ N) σ x = (‖coreForce (coreRadius δ N) σ x‖*‖x‖⁻¹) • x := by
  sorry

/-- (RS3) The rescaled paths are `C¹` with the right derivatives: for `x u i := core⁻¹ • (blockPath b (core u/W) i).1`, `v u i := W⁻¹ • (blockPath b (core u/W) i).2` we have `HasDerivAt x (v u i) u`
(chain rule with `blockPath_regular`: position derivative is the velocity; factor `core/W · core⁻¹ = W⁻¹`) and `HasDerivAt v ((core/W²) • force) u`. -/
theorem rescaled_paths_deriv {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (u : ℝ) (i : Fin N) :
    HasDerivAt (fun u' => (coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u'/bumpW b.δ N) i).1)
        ((bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).2) u ∧
    HasDerivAt (fun u' => (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u'/bumpW b.δ N) i).2)
        ((coreRadius b.δ N/(bumpW b.δ N)^2) • force b.δ b.σ (blockPath b (coreRadius b.δ N*u/bumpW b.δ N)) i) u := by
  sorry

/-- (RS4; corrected 2026-12-24, haikuC37: the unit vector is `X/‖X‖ = relN`, without the factor `core⁻¹`) Integrated velocity identity of the full scaled dynamics (change of variables `u = W s/core` in `intervalIntegral.integral_eq_sub_of_hasDerivAt`; continuity of the force along a collision-free path:
`coreForce` is continuous on `Pos`): `full.paths.v t i = full.paths.v 0 i + ∫ u in Icc 0 t, dimAccel p full.paths u i` (with `full.paths.f = 0`), using RS1-RS3. -/
theorem full_vel_ode {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (p : StressParams) (hp : p.N = N) (hsig : p.sigma = b.σ) (hlam : p.lam = localLambda b.δ N) (hT : 0 ≤ p.T) (t : ℝ) (ht : t ∈ Icc 0 p.T) (i : Fin N) :
    (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*t/bumpW b.δ N) i).2 =
      (bumpW b.δ N)⁻¹ • (blockPath b 0 i).2 +
      ∫ u in Icc 0 t, ((∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
        dimForce p (‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1-(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖/coreRadius b.δ N) •
          ((‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1-(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖)⁻¹ •
            ((blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1-(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1))) : Pos) := by
  sorry

/-- (RS5) Parameters: with `k = blockBudget b = ⌈Cstar p⌉₊`, `lam = localLambda`, `T = t W/core`, `D = 5`: `StressParams.Valid` holds for `N ≥ N₀`:
`1 ≤ k` (`Cstar p > 0`), `k + T ≤ N⁵` (`T ≤ localTime = N^{5/12-1.01δ}`), `k lam ≤ N^{-δ}` (`k lam = Cstar N^{-1.105 δ}`...: `k lam ≈ Cstar N^{1/6-δ/8} N^{-1/6-0.98δ}`), `p.T ≤ N^{5/12}`. -/
theorem stress_params_valid (δ σ Cstar : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCs : 0 < Cstar) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (k : ℕ) (T B : ℝ), (k:ℝ) = ⌈Cstar*likelihoodScale δ N⌉₊ → 0 ≤ T → T ≤ localTime δ N → 0 ≤ B →
      ∀ p : StressParams, p.N = N → p.k = k → p.T = T → p.lam = localLambda δ N → fixedStressParams p 5 δ σ B →
        p.Valid ∧ p.T ≤ (N:ℝ)^(5/12:ℝ) := by
  sorry

/-- (RS6) Selected set and growing list: given the active-set function of a valid trace, a final set `F ⊇ blockActive b es u` (`u ≤ t`) of cardinality `n ≤ k` and an embedding `e : Fin n ≃ F`,
`m u := univ.filter (fun i => cast (e i) ∈ blockActive b es (core u/W))` is a `GrowingList p` (monotone by `blockActive_monotone_measurable`; measurability of `{u | i ∈ m u}` is a preimage of an up-set under `u ↦ core u/W`). -/
theorem growing_list_of_trace {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : PrefixTrace b es) (p : StressParams) (hp : p.N = N) (n : ℕ)
    (emb : Fin n → Fin p.N) :
    GrowingList p (fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N))) := by
  sorry

/-- (RS7) Exterior occupation: `ExteriorOccupation p a full Cocc` follows from `RegularOccupation b es t Cocc` since `labels outside the final set ⊆ labels outside blockActive u` for `u ≤ t`
(`localCountM full.paths 1 τ (embed i) - localCountM a 1 τ i` is the sum over `j ∉ range embed` of `(1+‖x_ij‖/core)⁻³` at the scaled time `τ`; the summand is nonnegative so the sum over the smaller index set is bounded by the sum over `j ∉ blockActive b es u`, with `x = x_i(u)`). -/
theorem exterior_occupation_of_regular {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t Cocc : ℝ) (hocc : RegularOccupation b es t Cocc)
    (F : Finset (Fin N)) (hF : ∀ u ∈ Icc 0 t, blockActive b es u ⊆ F) (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j => j ∉ F ∧ j ≠ i),
      (1+‖(blockPath b u i).1-(blockPath b u j).1‖/coreRadius b.δ N)⁻¹^3) ≤ Cocc*(logScale N)^4 := by
  sorry

/-- (RS8) Change of variables for the three integrals (`u = core s/W`, `ds = (W/core) du`; RS1 for the integrands; `∑` over the embedding is a bijection onto the final set):
(a) `W² growingImpulse = blockImpulse`; (b) `growingExterior ≤ (1/W) physicalExterior(blockActive)` (norm of the vector sum `≤` sum of norms), hence `≤ Cext k H/W` when `blockExterior ≤ Cext k H`;
(c) `ext_sum`: `∫ ∑_i ‖a.f‖ ≤ (1/W) physicalExterior(final set) ≤ B k` with `B := 1` once `Cext H/W ≤ 1`.  Stated for the impulse (a); (b), (c) are the same computation with `‖·‖`. -/
theorem impulse_change_of_variables {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (hN : 2 ≤ N) (p : StressParams) (hp : p.N = N)
    (hT : p.T = t*bumpW b.δ N/coreRadius b.δ N) (ht : 0 ≤ t) (hsig : p.sigma = b.σ) (hlam : p.lam = localLambda b.δ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (n : ℕ) (a : StressPaths n) (emb : Fin n ↪ Fin p.N)
    (hpath : ∀ u ∈ Icc 0 p.T, ∀ i, a.x u i = (coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).1 ∧
        a.v u i = (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).2)
    (hcov : ∀ ℓ : Fin N, ℓ ∈ blockActive b es t ↔ ∃ i : Fin n, Fin.cast hp (emb i) = ℓ) :
    (bumpW b.δ N)^2*growingImpulse p a (fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N))) =
      blockImpulse b es t := by
  sorry

/-- (RS9) Score function (construction): `∃ g`, `StressScore p Cscore g`, `g (u,z) = -W^{-2} log f(t₀ + core u/W, (core z.1, W z.2))` for `u ∈ [0,p.T]`.
Define `g₀` by this formula for block times in the padded window (`f > 0`, `C⁴`, `RepulsiveData.smooth/positive`) and `g := χ(u) g₀` with a smooth time cutoff `χ = 1` on `[0,p.T]`, supported in the padded window (the window `[t₀, t₀+t] ⊂ [0,T]` has distance `≥ pad` to its boundary; `core/W` rescaling).
Bounds on `[0,p.T]`: `D_v² g = -D_v² log f` etc. in terms of `iteratedFDeriv j (score f t)` (`field_score_derivatives`, `j ≤ 2`); the factor `(1+p.T)` times spatial derivative `core/W` is `≤ core/W + t ≤ 1`;
the transport derivative `(∂_t + v·∇_x) D_v² log f = -E·∇_v D_v² log f - 2 ∇_x D_v ∇ log f` from `RepulsiveData.equation` (differentiate twice in `v`), bounded by `C`. [R: ~150; split regularity / bounds / transport identity] -/
theorem rescaled_score_exists (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ Cscore : ℝ, 0 < Cscore ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ), RepulsiveData T pad Cdata cdata f → ∀ (t₀ t : ℝ),
      t₀ ∈ Icc 0 T → t₀+t ≤ T → 0 ≤ t → t ≤ blockH N → ∀ p : StressParams, p.N = N → p.T = t*bumpW δ N/coreRadius δ N →
      ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧ ∀ u ∈ Icc 0 p.T, ∀ z : Phase,
        g (u,z) = -((bumpW δ N)^2)⁻¹*Real.log (f (t₀+coreRadius δ N*u/bumpW δ N) (coreRadius δ N • z.1,bumpW δ N • z.2)) := by
  sorry

/-- (RS10) Signed work change of variables: for `g` as in RS9 (`D_{v'} g = W⁻¹ score` by the chain rule: `gradient` of `v' ↦ -W^{-2} log f(…, W v')`),
`W² signedGrowingWork p a m g = blockSigned b es t (fun u => score b.f (b.t₀+u))` (RS1-RS2, `dimForce • relN`, `du = (W/core) ds`). -/
theorem signed_change_of_variables {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (hN : 2 ≤ N) (p : StressParams) (hp : p.N = N)
    (hT : p.T = t*bumpW b.δ N/coreRadius b.δ N) (ht : 0 ≤ t) (hsig : p.sigma = b.σ) (hlam : p.lam = localLambda b.δ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (n : ℕ) (a : StressPaths n) (emb : Fin n ↪ Fin p.N) (g : ℝ × Phase → ℝ)
    (hpath : ∀ u ∈ Icc 0 p.T, ∀ i, a.x u i = (coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).1 ∧
        a.v u i = (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).2)
    (hcov : ∀ ℓ : Fin N, ℓ ∈ blockActive b es t ↔ ∃ i : Fin n, Fin.cast hp (emb i) = ℓ)
    (hg : ∀ u ∈ Icc 0 p.T, ∀ z, g (u,z) = -((bumpW b.δ N)^2)⁻¹*Real.log (b.f (b.t₀+coreRadius b.δ N*u/bumpW b.δ N) (coreRadius b.δ N • z.1,bumpW b.δ N • z.2))) :
    (bumpW b.δ N)^2*signedGrowingWork p a (fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N))) g =
      blockSigned b es t (fun u => score b.f (b.t₀+u)) := by
  sorry

/-- (RS11) Assembly of `block_rescaling` (statement copied): `B := 1` (`ext_sum`: RS8(c) with `Cext H/W ≤ 1`), `Cscore` from RS9; for the block: `p` from `p.N=N, p.k = blockBudget b, p.T = tW/core, p.lam, D=5, delta, sigma, extBound = B` (RS5);
`n := card (finalBlockSet b es t)`, `embed` = enumeration, `a` = selected paths with `a.f` the exterior sum from outside the final set, `full.paths` = RS3-RS4 with `f = 0`; `StressData` (continuity, distinctness from `goodInitial`, `pos_ode`, `vel_ode` = RS4 for selected labels, `polyBound` from `‖x‖+‖v‖ ≤ N³`, `count`: card `≤ k`),
`FullStress.Valid`, `ExteriorOccupation` (RS7), `GrowingList` (RS6, with `blockActive_monotone_measurable`), RS8, RS9, RS10.  The hypothesis `EntryTraceValid` gives `PrefixTrace`.  [R: the longest assembly of the file; split in two lemmas: `rescaled_data_of_block` (StressData/FullStress) and the rest] -/
theorem block_rescaling_assembly (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ B Cscore : ℝ, 0 < B ∧ 0 < Cscore ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      ∃ p : StressParams, ∃ hN : p.N=N, p.k=blockBudget b ∧
        p.T=t*bumpW δ N/coreRadius δ N ∧ p.lam=localLambda δ N ∧
        fixedStressParams p 5 δ σ B ∧ p.T ≤ (N:ℝ)^(5/12:ℝ) ∧
      ∃ n : ℕ, ∃ a : StressPaths n, StressData p a ∧
      ∃ full : FullStress p a, full.Valid p a ∧ ExteriorOccupation p a full Cocc ∧
        (∀ u ∈ Icc 0 p.T, ∀ i : Fin p.N,
          full.paths.x u i = (coreRadius δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).1 ∧
          full.paths.v u i = (bumpW δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).2) ∧
        (∀ i : Fin p.N, i ∈ Set.range full.embed ↔
          (Fin.cast hN i) ∈ finalBlockSet b es t) ∧
      ∃ m : ℝ → Finset (Fin n), GrowingList p m ∧
        (∀ u ∈ Icc 0 p.T, ∀ i, i ∈ m u ↔ Fin.cast hN (full.embed i) ∈ blockActive b es (coreRadius δ N*u/bumpW δ N)) ∧
        growingExterior p a m ≤ Cext*(p.k:ℝ)*(blockH N)/(bumpW δ N) ∧
        (bumpW δ N)^2*growingImpulse p a m=blockImpulse b es t ∧
      ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧
        (∀ u ∈ Icc 0 p.T, ∀ z,
          g (u,z) = -((bumpW δ N)^2)⁻¹*
            Real.log (b.f (b.t₀+coreRadius δ N*u/bumpW δ N)
              (coreRadius δ N • z.1,bumpW δ N • z.2))) ∧
        (bumpW δ N)^2*signedGrowingWork p a m g=blockSigned b es t (fun u => score b.f (b.t₀+u)) := by
  sorry

end PartRS

/-! ## Part BA. `block_absolute_and_score` -/

section PartBA

/-- (BA1) Assembly of `block_absolute_and_score` (statement copied; ~60 lines, no new estimate): `block_rescaling` with `(Cstar, Cext, Cocc)` gives `B, Cscore, N₀₁` and the data `p, a, full, m, g`;
`block_work_rescaled` (D16, `LongProofs`) with `(δ, σ, B, Cocc, Cscore, 0, Cext)` gives `C, N₀₂`; apply it at `p`, `p.N = N ≥ max(N₀₁, N₀₂)` (hypotheses `fixedStressParams p 5 δ σ B`, `StressData`, `p.T ≤ N^{5/12}`, `p.lam = localLambda`, `full.Valid`, `ExteriorOccupation`, `GrowingList`);
read off `W² growingImpulse = blockImpulse` and `W² signedGrowingWork m g = blockSigned`.  The constant `C` depends on `(δ σ T pad Cdata cdata Cstar Cext Cocc)` only through `B`, `Cscore`. -/
theorem block_absolute_and_score_assembly (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      blockImpulse b es t ≤ C*k^2*W*s ∧
      |blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤
        C*(N:ℝ)^(δ/4)*(k^(3/2:ℝ)*W*s+k^2*s^2) := by
  sorry

end PartBA

/-! ## Part NR. `nominal_removable_bound` (B1/D15 with a nominal free-coordinate scale) -/

section PartNR

/-- The majorant (`positiveBump`) test with the nominal scale `Tnom` (same shape as `removableMajorant`). -/
noncomputable def nominalRemovableMajorant (Tnom : ℝ) (b : RemovableBumps) (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then positiveBump (freeCoordinate Tnom tz.1 tz.2-b.center i) else 0

/-- (NR1) D15 `R2` with `Tnom` in place of `p.T` (statement of `removable_slice_score` of `StressRest.lean`, generalised): for `1 ≤ Tnom`, `p.T ≤ Tnom`, the five quantities of `StressScore` for the nominal test and majorant at
`t ∈ [0,p.T]` (not a removal time) are `≤ C (1+Cb)`, resp. `≤ C`; the chain rule for `z ↦ ((x - t v)/Tnom, v)` costs `1/Tnom` per `x`-derivative, `(∂_t + v·∇_x)` annihilates functions of the free coordinate,
and `(1 + p.T)/Tnom ≤ 2` because `p.T ≤ Tnom` and `1 ≤ Tnom` (the latter from `1 ≤ p.k ≤ Tnom`).  This is the ONLY place where the factor `(1+p.T)` of `StressScore` meets the scale `Tnom`. -/
theorem nominal_slice_score :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : StressParams) (Tnom Cb : ℝ) (b : RemovableBumps), 1 ≤ Tnom → p.T ≤ Tnom → b.Valid p Cb →
      ∀ t ∈ Icc 0 p.T, (∀ α, t ≠ b.removal α) → ∀ z : Phase,
        (‖velHess (nominalRemovableTest Tnom b) t z‖ + ‖fderiv ℝ (fun v => velHess (nominalRemovableTest Tnom b) t (z.1, v)) z.2‖ +
          (1 + p.T) * (‖fderiv ℝ (fun x => velGrad (nominalRemovableTest Tnom b) t (x, z.2)) z.1‖ +
            ‖fderiv ℝ (fun y : ℝ × Phase => velHess (nominalRemovableTest Tnom b) y.1 y.2) (t, z) (1, (z.2, 0))‖) ≤ C * (1 + Cb)) ∧
        (‖velHess (nominalRemovableMajorant Tnom b) t z‖ + ‖fderiv ℝ (fun v => velHess (nominalRemovableMajorant Tnom b) t (z.1, v)) z.2‖ +
          (1 + p.T) * (‖fderiv ℝ (fun x => velGrad (nominalRemovableMajorant Tnom b) t (x, z.2)) z.1‖ +
            ‖fderiv ℝ (fun y : ℝ × Phase => velHess (nominalRemovableMajorant Tnom b) y.1 y.2) (t, z) (1, (z.2, 0))‖) ≤ C) := by
  sorry

/-- (NR2) The remaining D15 lemmas (`removable_budget_form`, `removal_jump_count`, `removed_value_budget`, `absorb_removal` of `StressRest.lean`, parts R3-R6) are re-run with the replacements
`freeCoordinate p.T ↦ freeCoordinate Tnom` (in `bumpAtChord`, `removedValue`, `removalJump`), `1 ≤ p.T ↦ 1 ≤ Tnom`, `(p.k:ℝ) ≤ p.T ↦ (p.k:ℝ) ≤ Tnom` and the threshold `r > T ↦ r > Tnom` in the long-pair count (`λ k³/Tnom ≤ λ k²`).
For short pairs `r ≤ Tnom`, `‖w‖ ≤ 11`: free coordinates of the chord points differ by `≤ r/Tnom + (t/Tnom)‖w‖ ≤ 12`, so `positiveBump` at the two endpoints are comparable.
The integration range `[0,p.T] ⊂ [0,Tnom]` and the budgets `budgetT p a p.T` etc. are unchanged.  RECOMMENDATION: write these lemmas ONCE with `Tnom` and a hypothesis `p.T ≤ Tnom`; `removable_work_bound` is the case `Tnom = p.T` (NR3 below).  No statement of this file is needed beyond NR1 and NR3 because the writers of `StressRest.lean` follow this recipe. -/
theorem nominal_removable_bound_assembly (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      ∀ Tnom : ℝ, p.T ≤ Tnom → (p.k:ℝ) ≤ Tnom →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
        |signedGrowingWork p a m (nominalRemovableTest Tnom b)| ≤ C*workScale p delta' := by
  sorry

/-- (NR3) `removable_work_bound` (D15) is the special case `Tnom = p.T` of the nominal bound: `nominalRemovableTest p.T b = removableTest p b` by `rfl`, hypotheses `p.T ≤ p.T`, `(p.k:ℝ) ≤ p.T` are given.
~20 lines; this removes the duplicate proof of D15. -/
theorem removable_work_bound_from_nominal (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k:ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C*workScale p delta' := by
  sorry

end PartNR

/-! ## Part EB. The encounter bumps as a removable family (used by `block_entry_count` and `growing_block_test`) -/

section PartEB

/-- (EB1) For a trace whose entry times are all `≤ b.len` (the truncated block `b.cut t` with `es.take l`; there are no future entries), the encounter bumps form a valid removable family in the stress variables, with `Tnom = localTime δ N = H W/core`:
centres `(x_j(0)/(H W), v_j(0)/W)` of the encountered groups (distinct launch groups are not joined by a launch edge, so their free-coordinate distance is `> 100`: separation `≥ 1`), `bump = ψ ⊗ ψ` (support in the phase ball of radius `10 √2 < 20`, derivatives `≤ Cbump(ψ)`),
removal times `W · e.time/core ∈ [0, p.T]` (Correction 2026-12-24: the earlier text had `core · e.time/W`), `m = ♯ encounter entries ≤ ♯ entries ≤ card (blockActive b es b.len) ≤ k`.
Statement: there is `bu : RemovableBumps` with `bu.Valid p Cbump` and, for all `s ∈ [0,p.T]`, `z`:
`(bumpW)² * (nominalRemovableTest Tnom bu (s,z)) = encounterBump ψ b es (core s/W) (core•z.1, W•z.2)` (up to the null set of removal times) and the same for `velGrad`.  [~120 lines] -/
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

/-- (EB2) Signed work of the encounter bumps (assembly, ~80 lines), at the END `t = b.len` of a block whose trace has all entry times `≤ b.len` (apply to `b.cut t`, `es.take l`): `block_rescaling` (data `p, a, full, m` with `Cext`, `Cocc`) + `prefix_input_from_occupation` (`Cinput`) + `nominal_removable_bound` at `Tnom = localTime`
(`p.T ≤ Tnom` since `len ≤ H`, `k ≤ Tnom` since `N^{1/6-δ/8} ≤ N^{5/12-1.01δ}`; `growingExterior ≤ Cext k H/W ≤ Cext k`) + EB1 + change of variables RS10 for the bump instead of the score.  Conclusion in physical variables:
`|blockSigned b es b.len (∇_v encounterBump ψ b es)| ≤ C N^{δ/4} (k^{3/2} W s + k² s²)`.  This is the bound that `block_entry_count` needs on its right side. -/
theorem encounter_bump_work_bound (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ) (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → (∀ e ∈ es, e.time ≤ b.len) → (blockActive b es b.len).card ≤ blockBudget b →
        blockExterior b es b.len ≤ Cext*blockBudget b*blockH N → RegularOccupation b es b.len Cocc →
        |blockSigned b es b.len (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| ≤
          C*(N:ℝ)^(δ/4)*(((blockBudget b:ℝ))^(3/2:ℝ)*bumpW δ N*scatterS δ N+((blockBudget b:ℝ))^2*(scatterS δ N)^2) := by
  sorry

end PartEB

/-! ## Part MI. `mixed_impulse_bound` (B7 = D32, BLOCKING-D2b section D32) -/

section PartMI

/-- (MI1) `radialLog_facts` is PROVED in `Blocks/Impulse.lean` (names `rlog_monotone`, `rlogCoef_bounds`, ...).  Still needed: the size bounds on polynomially bounded `r` (`‖radialLog ε x‖ ≤ C L` for `ε ≥ N^{-1}`, `‖x‖ ≤ N^C`; `‖D radialLog ε x‖ ≤ C L/(ε+‖x‖)`):
`log(1+t) ≤ t` for `r ≤ ε`, logarithmic cap otherwise. -/
theorem radialLog_size_bounds (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (x : Pos), 0 < ε → 1 ≤ ε⁻¹ → ε⁻¹ ≤ A → ‖x‖ ≤ A →
      ‖radialLog ε x‖ ≤ C*Real.log (2+A) ∧ ‖fderiv ℝ (radialLog ε) x‖ ≤ C*Real.log (2+A)/(ε+‖x‖) := by
  sorry

/-- (MI2) `J = velocityJ W`: `‖J v‖ ≤ 1/(2W)`, `‖DJ‖ ≤ C/W²`, `‖D²J‖ ≤ C/W³` (rescaling `J = W⁻¹ j(v/W)`, `j(v) = v/(1+‖v‖²)` rational with bounded derivatives; `fderiv` formula is part of `radialLog_facts`). -/
theorem velocityJ_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ) (v : Pos), 0 < W →
    ‖velocityJ W v‖ ≤ 1/(2*W) ∧ ‖fderiv ℝ (velocityJ W) v‖ ≤ C/W^2 ∧ ‖fderiv ℝ (fderiv ℝ (velocityJ W)) v‖ ≤ C/W^3 := by
  sorry

/-- (MI3) Row bounds for the test `mixedTest` (deterministic given the continued-source packing `≤ Cocc L³` in `2 gR`-balls and `‖radialLog‖ ≤ C L`, `‖J‖ ≤ 1/(2W)`):
`|mixedTest χ b es u| ≤ C L⁴ s² k/W` for every `u ≤ t` (at most `C L³` supported sources `j` per active `i`; `|χ| ≤ 1`), and the same bound for the sum over the active labels `i` of the row of `i` taken at its own entry time `a i ∈ [0,t]`.
Correction 2026-12-24 (chief): the second clause was a sum of jumps over all entries, also those after `t`, which the hypotheses do not control (found by haikuC37). The jumps are not needed: see MI4. -/
theorem mixed_endpoint_and_rows (δ σ Cstar C₀ Cocc : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.Cstar = Cstar → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      (∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      (∀ u ∈ Icc 0 t, |mixedTest χ b es u| ≤ C*logScale N^4*(scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N) ∧
      ∀ a : Fin N → ℝ, (∀ i, a i ∈ Icc 0 t) →
        (scatterS δ N)^2 * ∑ i ∈ blockActive b es t, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          (let x := (blockPath b (a i) i).1-continuedPosition b es (a i) j
           let v := (blockPath b (a i) i).2-(blockInitial b j).2
           |χ (‖x‖/groupRadius N)*inner ℝ (radialLog (coreRadius b.δ N) x) (velocityJ (bumpW b.δ N) v)|) ≤
          C*logScale N^4*(scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N := by
  sorry

/-- (MI4) Pointwise structure of the derivative (D32 steps 2-3): on each interval of constant active set, outside entry times, `mixedTest` is differentiable (positions and velocities `C¹`, `radialLog`, `velocityJ` smooth, `χ` smooth; continued sources move freely) with
`deriv = main u + err u`, where `main u ≥ 0` dominates the physical mixed impulse integrand: `∑_{i ∈ active} ∑_{j ∉ active, ‖X_i - X_j‖ ≤ gR} F_ij ≤ C main u` (for genuine regular pairs `r ≤ b` with `|v| ≥ W/2`:
`main ≥ s² F · ‖v‖²/((ε+r)(W²+‖v‖²)) ≥ s² F/(5 (ε+r))`, `F ≤ C s²/(ε+r)`; the correction `‖x‖ d0/…` is `≤ CL d0/W = o(1)` before entry and `0` after), and `∫_0^t |err|` is bounded by the sum of FOUR integrated errors:
(a) annulus `b < r ≤ 2b`: `C L⁴ s² k H/b`; (b) exterior acceleration: `C L⁴ s² E_B/W²` (`‖DJ‖ ≤ C/W²`, exterior part of the acceleration of active labels = `blockExterior`); (c) internal pair terms: `D J` difference `C L⁴ s² P_B/W³` with `P_B := blockImpulse`, cutoff differences `C L⁴ s⁴ k² H/(b W²)`, and the rank-one loss absorbed by `main` (`F_il r_il ≤ C s²`).
Stated as an inequality between integrals (the main term is not named): for the integrand `Yint u := ∑_{i ∈ active} ∑_{j ∉ active, ‖X_i-X_j‖ ≤ gR} F_ij`,
`mixedImpulse b es t ≤ C (|mixedTest t| + rows at entry + errors(a)+(b)+(c))`.  No jump sum (chief, 2026-12-24): exchange the sums. `i` is active exactly on `[a i, ∞)`, `a i` its first active time. For a fixed pair `(i, j)` the summand `Φ_ij` (`mixedTerm`) is absolutely continuous in `u`
(`continuedPosition` is continuous and piecewise `C¹`), so `Φ_ij(t) = Φ_ij(a i) + ∫_{a i}^t Φ_ij'`; multiply by `s²`, sum over `i ∈ blockActive t` and `j`: `mixedTest t = (rows at entry, MI3) + s² ∫_0^t ∑_{i ∈ active u} ∑_j Φ_ij'(u) du`.
All estimates of the derivative are made at fixed `u`, after summation.
Correction 2026-12-24 (auditor, accepted by the chief): hypothesis `σ ≤ 1` added. The core force has size `charge ε⁻² (r/ε)^(1-σ)` for `r < ε`, unbounded as `r → 0` when `σ > 1`, but the proof uses `F_ij ≤ 2 s²/(ε+r)` and `F_ij r_ij ≤ s²`. All uses have `0 < σ < δ/2`. See `MixedSplit.lean` for the split. [R: ~600 lines in total; split (MI4a) pointwise main-term lower bound, (MI4b) annulus, (MI4c) exterior, (MI4d) internal identity with monotone `DJ` and rank-one, (MI4e) the exchange identity above] -/
theorem mixed_integral_inequality (δ σ Cstar C₀ Cocc Cext : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : σ ≤ 1) (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.Cstar = Cstar → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b → RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      mixedImpulse b es t ≤ C*logScale N^K*
        ((scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N + (scatterS δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N +
          (scatterS δ N)^2*blockExterior b es t/(bumpW δ N)^2 + (scatterS δ N)^2*blockImpulse b es t/(bumpW δ N)^3 +
          (scatterS δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW δ N)^2)) := by
  sorry

/-- (MI5) Scale arithmetic: with `k := blockBudget b`, `E ≤ Cext k H`, `P ≤ Cwork k² W s`, `λ = s²/W²`, the bracket of MI4 divided by `k H` is
`≤ C L^K (s²/(W H) + (1+kλ) s²/gR + λ + kλ s/H)` for `N ≥ N₀` (`s²E/(W² kH)=Cext s²/W²=Cext λ`; `s² P/(W³ k H) = Cwork k s³/(W² H)= Cwork kλ s/H`; `s⁴ k² H/(gR W² k H) = λ k s²/gR`; so the second error term gives `(1+kλ)s²/gR`).
Pure algebra on real numbers. -/
theorem mixed_scale_arith (s W H gR k E P Cext Cwork : ℝ) (hCext : 0 ≤ Cext) (hCwork : 0 ≤ Cwork) (hs : 0 < s) (hW : 0 < W) (hH : 0 < H) (hgR : 0 < gR) (hk : 0 < k)
    (hE : E ≤ Cext*k*H) (hP : P ≤ Cwork*k^2*W*s) :
    s^2*k/W + s^2*k*H/gR + s^2*E/W^2 + s^2*P/W^3 + s^4*k^2*H/(gR*W^2) ≤
      (1+Cext+Cwork)*k*H*(s^2/(W*H) + (1+k*(s^2/W^2))*(s^2/gR) + s^2/W^2 + k*(s^2/W^2)*(s/H)) := by
  sorry

/-- (MI6) Assembly of `mixed_impulse_bound` (statement copied): MI4 (+ MI3) on the capped prefix, then MI5; the hypotheses `blockImpulse ≤ Cwork k² W s`, `blockExterior ≤ Cext k H` are inputs (from `block_absolute_and_score`, `regular_crossing` of the caller);
the a-priori `mixedImpulse ≤ kH` enters only through the validity of the continuation (first-contact argument is in `growing_block_test`).  `C`, `K` after `Cocc, Cext, Cwork`, `N₀` after all. -/
theorem mixed_impulse_bound_assembly (δ σ Cstar C₀ Cocc Cext Cwork : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hocc : 0 < Cocc) (hext : 0 < Cext) (hw : 0 < Cwork) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      mixedImpulse b es t ≤ blockBudget b*blockH N →
      RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      blockExterior b es t ≤ Cext*blockBudget b*blockH N →
      blockImpulse b es t ≤ Cwork*(blockBudget b:ℝ)^2*bumpW δ N*scatterS δ N →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      let lam := localLambda δ N
      mixedImpulse b es t ≤ C*logScale N^K*k*blockH N*
        (s^2/(W*blockH N)+(1+k*lam)*s^2/groupRadius N+lam+k*lam*s/blockH N) := by
  sorry

end PartMI

/-! ## Part EC. `velocity_entry_charge` (B5) -/

section PartEC

/-- (EC1) Group virial (deterministic, `projected_virial` V1 applied to the launch group `G` entering at time `0`, all other labels entering at `τ+1`): for `G` with `|G| ≤ m₀`, `m₀ ≥ 1`,
`∫_0^τ ∑_{i<j ∈ G} F_ij (1 + |w_ij|/s) ≤ C (m₀³ s + m₀ · Ext_G(τ))`, `Ext_G(τ) = ∫_0^τ ∑_{i ∈ G} ∑_{j ∉ G} F_ij`.  Consequently every `j ∈ G` has `‖v_j(τ) - v_j(0)‖ ≤ C (m₀³ s + (1+m₀) Ext_G(τ))`
(internal impulse `≤` the `1`-weighted part; external impulse `≤ Ext_G`; `HasDerivAt` of the velocity is the force `field`). -/
theorem group_velocity_change (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ τ : ℝ, 0 ≤ τ → ∀ G : Finset (Fin N), ∀ m₀ : ℕ, 1 ≤ m₀ → G.card ≤ m₀ →
      ∀ j ∈ G, ‖(particleFlow δ σ τ Z j).2-(Z j).2‖ ≤
        C*((m₀:ℝ)^3*scatterS δ N+(1+m₀)*∫ u in Icc 0 τ, ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l) := by
  sorry

/-- (EC2) External impulse on a regular entering group (deterministic given RC6 and the far row): for an entry `e` of a valid trace with `e.time ≤ t`, `G = e.labels` (`|G| ≤ m₀` for `G ∩ initialBlockSet = ∅`),
`∫_0^{e.time} ∑_{i ∈ G} ∑_{l ∉ G} F_il ≤ m₀ Cfar H + ∫_0^{e.time} ∑_{i ∈ active} ∑_{l ∈ G, l ∉ active, ‖X_i - X_l‖ ≤ gR} F_il + m₀ C L^K s²(W⁻¹ + H/gR)`
(pairs at distance `≥ d`: far row; pairs `l ∈ G`, `i` active, distance `< d ≤ gR`: the mixed integrand of the conclusion; `i` non-active, `i ∉ G`: a different regular launch group (groups enter whole and are disjoint), `regularCrossImpulse`). -/
theorem entering_group_external_impulse {N : ℕ} (δ σ Cfar C Cocc : ℝ) (K : ℕ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (e : GroupEntry N) (he : e ∈ es)
    (hδ : b.δ = δ ∧ b.σ = σ) (hσ : 0 < σ) (hσ' : σ < 1)
    (hfar : ∀ u ∈ Icc 0 e.time, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfar)
    (hcross : ∀ i, regularCrossImpulse b es 0 e.time i ≤ C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+e.time/groupRadius N))
    (hd : stepSide b.tuning N ≤ groupRadius N) (hH : e.time ≤ blockH N) :
    (∫ u in Icc 0 e.time, ∑ i ∈ e.labels, ∑ l ∈ Finset.univ.filter (fun l => l ∉ e.labels), physicalPairForce δ σ (blockPath b u) i l) ≤
      (e.labels.card:ℝ)*Cfar*blockH N +
      (∫ u in Icc 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
        physicalPairForce δ σ (blockPath b u) i l) +
      (e.labels.card:ℝ)*C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+blockH N/groupRadius N) := by
  sorry

/-- (EC3) Algebra: with `V ≤ C₁ (m₀³ s + (1+m₀)(m₀ Cfar H + Y + m₀ ε H))`, `V = C₀ H` (velocity trigger: equality at the entry time by continuity) and `C₀ := 4 C₁ (1+m₀)(m₀ Cfar + m₀ + 1) + 1`,
`s ≤ H/(4 C₁ m₀³)`, `ε ≤ 1` we get `H ≤ C Y`, `C = 4 C₁(1+m₀)/ ...`. -/
theorem charge_arith (C₁ m₀ Cfar s H Y V ε C₀ : ℝ) (hC₁ : 0 < C₁) (hm : 1 ≤ m₀) (hCf : 0 < Cfar) (hH : 0 < H) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs' : C₁*m₀^3*s ≤ H/4) (hV : V ≤ C₁*(m₀^3*s+(1+m₀)*(m₀*Cfar*H+Y+m₀*ε*H))) (hC₀ : 4*C₁*(1+m₀)*(m₀*Cfar+m₀+1)+1 ≤ C₀) (hVe : C₀*H ≤ V) :
    H ≤ 4*C₁*(1+m₀)*Y := by
  sorry

/-- (EC4) Assembly of `velocity_entry_charge` (statement copied; the hypothesis `(blockActive b es t).card ≤ blockBudget b` is NOT used by EC1-EC3 and may be dropped, see md section 0): `C₁` from EC1; `Cfar` and `m₀` are inputs;
`C₀ := 4 C₁ (1+m₀)(m₀ Cfar+m₀+1)+1` (independent of `N`, of `Cstar`, and of everything after); `C := 4 C₁ (1+m₀)`; `C, ε = C' L^K s²(W⁻¹+H/gR)/H → 0` from `regular_crossing` (its `C, K` do not depend on `C₀`); `N₀` after `C₀`, `Cstar`. -/
theorem velocity_entry_charge_assembly (δ σ T pad Cdata cdata Cstar Cfar : ℝ) (m₀ : ℕ)
    (hm₀ : 1 ≤ m₀) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hfC : 0 < Cfar) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ → b.m₀=m₀ →
        b.tuning=tuning → RepulsiveData T pad Cdata cdata b.f →
        b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
        0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        (∀ u ∈ Icc 0 t, ∀ x : Pos,
          ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
            ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
          stepSide tuning N ≤ pairDist (blockPath b u) i j),
           physicalPairForce δ σ (blockPath b u) i j ≤ Cfar) →
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
        ∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
          blockH N ≤ C*(∫ u in Icc 0 e.time,
            ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
              l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
              physicalPairForce δ σ (blockPath b u) i l) := by
  sorry

end PartEC

/-! ## Part BE. `block_entry_count` (B8) -/

section PartBE

/-- Number of encounter entries up to time `t`. -/
noncomputable def encounterCount {N : ℕ} (es : List (GroupEntry N)) (t : ℝ) : ℕ :=
  (es.filter (fun e => decide (e.time ≤ t ∧ ∃ i j, e.cause = EntryCause.encounter i j))).length

/-- Number of velocity entries up to time `t`. -/
noncomputable def velocityCount {N : ℕ} (es : List (GroupEntry N)) (t : ℝ) : ℕ :=
  (es.filter (fun e => decide (e.time ≤ t ∧ ∃ j, e.cause = EntryCause.velocity j))).length

/-- (BE1) Card decomposition (deterministic): `card (blockActive b es t) ≤ card (initialBlockSet b) + m₀ (encounterCount es t + velocityCount es t)`; entries are disjoint launch groups of labels outside `initialBlockSet`, of size `≤ m₀`. -/
theorem active_card_decomposition {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hgrp : ∀ i ∉ initialBlockSet b, (launchGroup b.δ (blockInitial b) i).card ≤ b.m₀) (t : ℝ) :
    ((blockActive b es t).card:ℝ) ≤ (initialBlockSet b).card + (b.m₀:ℝ)*((encounterCount es t:ℝ)+(velocityCount es t:ℝ)) := by
  sorry

/-- (BE2) Velocity entries are paid by the mixed impulse (disjoint label sets, hypothesis of `block_entry_count` for each entry): `H · velocityCount es t ≤ Cext · mixedImpulse b es t`
(`∑_e ∫_0^{e.time} ∑_{i active} ∑_{l ∈ e.labels, l ∉ active, dist ≤ gR} F ≤ mixedImpulse b es t`, since the sets `e.labels` are pairwise disjoint and `e.time ≤ t`). -/
theorem velocity_count_bound {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t Cext : ℝ) (hext : 0 < Cext)
    (hcharge : ∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
        blockH N ≤ Cext*(∫ u in Icc 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
            l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l)) :
    (velocityCount es t:ℝ)*blockH N ≤ Cext*mixedImpulse b es t := by
  sorry

/-- (BE3) Separation and plateau (deterministic, `N ≥ N₀(C₀)`), `ψ` an `EntryBump`, valid trace:
(a) the bump of an entry `e'` vanishes at every label `l` of ANOTHER launch group that satisfies the velocity guard on `[0,u]` (free-coordinate distance `> 100 - o(1) > 10`: different launch groups are not joined by an edge, `‖Δv‖ ≤ 2 C₀ H ≪ W`, `C₀ H²/(HW) = C₀ H/W ≪ 1`);
in particular `Φ(0) = 0` and entering labels add nothing to `Φ` (an entering label satisfies the guard at its entry time);
(b) for an encounter entry `e = (i,j)` triggered at `τ = e.time`: both `ψ`-factors at `i` equal `1` (`dist ≤ gR`, `‖Δv‖ ≤ W`, `τ ≤ H`: `‖(x_i - τ v_i - x_j(0))/(HW)‖ ≤ 2 < 5`, `‖(v_i - v_j(0))/W‖ ≤ 2 < 5`), so the removal of the bump of `e` at `τ` loses `W²`. -/
theorem bump_separation_plateau (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N → ∀ es, EntryTraceValid b es →
      (∀ e' ∈ es, ∀ u ∈ Icc 0 b.len, ∀ l, (∀ s ∈ Icc 0 u, ‖(blockPath b s l).2-(blockInitial b l).2‖ ≤ b.C₀*blockH N) →
        ¬ sameLaunchGroup b.δ (blockInitial b) l (causeLabel e'.cause) →
        encounterBump ψ b [e'] u (blockPath b u l) = 0) ∧
      (∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j →
        ψ (((blockH N*bumpW δ N)⁻¹) • ((blockPath b e.time i).1-e.time • (blockPath b e.time i).2-(blockInitial b j).1)) = 1 ∧
        ψ ((bumpW δ N)⁻¹ • ((blockPath b e.time i).2-(blockInitial b j).2)) = 1) := by
  sorry

/-- (BE4) Test-function identity (deterministic calculus; free transport kills `∂_u + v·∇_x` of every bump, only the force acts): with
`Φ(u) = ∑_{i ∈ blockActive b es u} encounterBump ψ b es u (blockPath b u i)` (all bumps of `es`) and `A u z = gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2`:
`Φ(t) + W² · encounterCount es t ≤ |blockSigned b es t A| + C_ψ W · blockExterior b es t`, with `C_ψ = sup ‖∇ψ‖ + ...` (BE3: `Φ(0) = 0`, additions `= 0`, each encounter removal at its own plateau point loses `≥ W²`, other removals lose `≥ 0`, `Φ ≥ 0`).
Integral term: `∑_{i<j active} F_ij n_ij · (A_i - A_j)` is `blockSigned` (the definition uses `q • coreForce x_ij = F n_ij`); the acceleration of `i` is the force of active mates + the force of non-active labels, the latter paired with `∇_v B` (`‖∇_v B‖ ≤ C_ψ W`) is `≤ C_ψ W · (first term of blockExterior)`. [R: ~140; ties: removal before addition] -/
theorem bump_sum_identity (δ σ C₀ : ℝ) (ψ : Pos → ℝ) (hψ : EntryBump ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) (hC₀ : 0 < C₀) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (bumpW δ N)^2*(encounterCount es t:ℝ) ≤
        |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| + Cψ*bumpW δ N*blockExterior b es t := by
  sorry

/-- (BE5) Assembly of `block_entry_count` (statement copied; the hypothesis `(blockActive b es t).card ≤ blockBudget b` is not used by the proof; it is applied to the truncated block `b.cut t` with `es.take l` (`Blocks/Truncate.lean`), so that the bumps of `es.take l` have no future entry and at most `k` bumps; the proof gives the bound with `blockExterior b es t ≤ Cext (N(t) H + mixed)` for `N(t) = card (blockActive b es t)` as hypothesis, which is the form the bootstrap needs):
BE1 + BE2 + BE4: `N(t) ≤ |initial| + m₀ (encounterCount + velocityCount) ≤ (1+m₀) p + m₀ (Cext mixed/H + (|signed|/W² + Cψ ext/W))`. -/
theorem block_entry_count_assembly (δ σ Cstar C₀ Cext : ℝ)
    (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hext : 0 < Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es →
      (initialBlockSet b).card ≤ (1+b.m₀:ℕ)*likelihoodScale δ N →
      (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
    ∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b →
      blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) →
      (∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
        blockH N ≤ Cext*(∫ u in Icc 0 e.time,
          ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
            l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
            physicalPairForce δ σ (blockPath b u) i l)) →
      ((blockActive b es t).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale δ N +
        C*(b.m₀:ℝ)*(mixedImpulse b es t/blockH N+
          |blockSigned b es t (fun u z => gradient
            (fun v => encounterBump ψ b es u (z.1,v)) z.2)|/(bumpW δ N)^2+
          blockExterior b es t/bumpW δ N) := by
  sorry

end PartBE

/-! ## Part GB. `growing_block_test` (B1, B3-B8: the bootstrap and the constant chain) -/

section PartGB

/-- (GB1) Launch event transferred to the law at time `0` (deterministic bookkeeping + library):
`launch_group_test δ ..` (with `a := B+4`; it returns `m₀` depending only on `δ`) at the single time `t₀` and `transferred_tests` (`K = 0`, `times = {t₀}`, `A = {t₀} ×ˢ Gcompl_{t₀}`, measurable as a product of a measurable singleton and a measurable set, slice at `t ≠ t₀` empty,
slice at `t₀` has law `≤ 1 * exp(-a p)`) applied to the particle flow at `t₀`, intersected with `goodInitial` (null complement, as in `Likelihood/Stop.lean` l.631-639) through `outer_sampleGood_inter`.
Conclusion: for `Z ∈ G` with `t₀ ≤ stopTime`, the CONFIGURATION `blockInitial`, i.e. `particleFlow δ σ t₀ Z`, has the launch properties of `launch_group_test` (the `omitted` set, `|initialExceptional| ≤ (1+m₀) p`, positions bounded, free-ball counts `≤ Cfar L³` at radius `10 gR` for `omitted`-free labels).
Quantifier order: `m₀` (depends on `δ` only), then `Cfar, C, c, N₀` after `B`, before `f`. [~70 lines] -/
theorem launch_event_transfer (δ σ T pad Cdata cdata B : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ Cfar C c : ℝ, 0 < Cfar ∧ 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₀ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N),
            (omitted.card:ℝ) ≤ likelihoodScale δ N ∧
            ((initialExceptional δ (particleFlow δ σ t₀ Z) m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N ∧
            (∀ i, ‖(particleFlow δ σ t₀ Z i).1‖+‖(particleFlow δ σ t₀ Z i).2‖ ≤ N) ∧
            ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos,
              ((Finset.univ.filter (fun i => i ∉ omitted ∧
                ‖freePosition (particleFlow δ σ t₀ Z) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3 := by
  sorry

/-- (GB2a) Entries add whole groups: `card (activePrefix b (es.take (l+1))) ≤ card (activePrefix b (es.take l)) + card es[l].labels` (`List.take_succ`, `foldl` of unions, `Finset.card_union_le`).  [~15 lines] -/
theorem activePrefix_card_succ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (l : ℕ) (hl : l < es.length) :
    (activePrefix b (es.take (l+1))).card ≤ (activePrefix b (es.take l)).card + es[l].labels.card := by
  sorry

/-- (GB2b) INDUCTION ON THE NUMBER OF ENTRIES (replaces the bootstrap in time; ties are handled by the order in the list, see `Blocks/Truncate.lean`): if `card (initialBlockSet) ≤ K`, every entry has `≤ m₀` labels,
and the step `card (activePrefix b (es.take l)) ≤ K → card (activePrefix b (es.take l)) + m₀ ≤ K` holds for every `l < es.length`, then `card (activePrefix b (es.take l)) ≤ K` for all `l ≤ es.length`.  [~20 lines] -/
theorem cap_induction {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (m₀ K : ℕ)
    (hent : ∀ e ∈ es, e.labels.card ≤ m₀) (h0 : (initialBlockSet b).card ≤ K)
    (hstep : ∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ K → (activePrefix b (es.take l)).card+m₀ ≤ K) :
    ∀ l, l ≤ es.length → (activePrefix b (es.take l)).card ≤ K := by
  sorry

/-- (GB2c) Cap for all times from the cap for all prefixes: `blockActive b es t = activePrefix b (es.take l)` for `l = ♯{e ∈ es | e.time ≤ t}` (`es` sorted by time, clause of `EntryTraceValid`; `blockActive_take`).  [~25 lines] -/
theorem cap_all_times {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (K : ℕ)
    (h : ∀ l, l ≤ es.length → (activePrefix b (es.take l)).card ≤ K) : ∀ t, (blockActive b es t).card ≤ K := by
  sorry

/-- (GB4) Polynomial a priori bound (deterministic): on a block of length `≤ H`, positions and speeds stay `≤ N³` if they are `≤ N` at the start:
`‖force on i‖ ≤ q core⁻² = N^{1/3-2δ}` per pair (`coreForce` bounded by `core⁻²`, `core = N^{-2/3+δ}`), at most `N` partners, time `≤ H`, so velocity change `≤ N^{4/3}H ≤ N` and position change `≤ H (N+N) `. [~40 lines] -/
theorem block_polynomial_bound (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ i, ‖(blockInitial b i).1‖+‖(blockInitial b i).2‖ ≤ N) →
      ∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3 := by
  sorry

/-- (GB3) TRUNCATION INTERFACE (chief's decision; no tie lemma, no `L⁴`): the induction step of `cap_induction` and the final bounds, with the constants chain of md section 5.
For `l < es.length` put `t := es[l].time` (entries `es.take l` have times `≤ t`, entries `es.drop l` times `≥ t`: sorted trace).  `EntryTraceValid.cut` gives the valid trace `es.take l` of `b.cut t`; `blockActive_take_end` gives `blockActive (b.cut t) (es.take l) t = activePrefix b (es.take l)`.
Part (i) [step]: if `card (activePrefix b (es.take l)) ≤ blockBudget b` then, for `N ≥ N₀`, `card (activePrefix b (es.take l)) + m₀ ≤ blockBudget b`.  Proof: the cap holds on all of `[0,t]` (monotone); `mixedImpulse ≤ kH` on `[0,t]` by continuity of `u ↦ mixedImpulse` (starts at `0`, `mixed_impulse_bound` gives `≤ C k H N^{-cδ} < kH` while it is `≤ kH`; apply the consumers to `(b.cut t, es.take l)` at `u ≤ t`);
then `regular_block_geometry`, `regular_crossing` (`Cext`), `velocity_entry_charge`, `encounter_bump_work_bound` (all entries `≤ t`, no future bumps, `≤ k` bumps) and `block_entry_count`: `card ≤ (1+m₀) p + C(...) ≤ (1+m₀) p + o(p) ≤ blockBudget b - m₀` because `Cstar ≥ m₀+2`.
Part (ii) [final]: if the cap holds for all `t ∈ [0, len]` then for every `t ∈ [0,len]`, `mixedImpulse b es t + |blockSigned b es t score| ≤ C p H N^{-γ}`: the consumers apply directly to `(b, es, t)` (`t < b.len` is allowed by their statements), `mixed_impulse_bound` + `block_absolute_and_score`; `mixed ≤ kH` by continuity as above.
Constants: `m₀, Cfar` given (from GB1); `C γ C₀ Cstar` here (order: `Cocc, C_rc` independent of `C₀, Cstar`; `C₀` from `velocity_entry_charge`; `Cstar := m₀+2`; `Cext`; `Cwork`; `N₀` last).  [R: ~150 lines per part; step (i) split in GB3a mixed continuation, GB3b entry count assembly] -/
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

/-- (GB6) Assembly of `growing_block_test` (statement copied): constants `m₀, Cfar` from GB1; `C, γ, C₀, Cstar` from GB5; `(c, C')` from GB1; `G` from GB1 for `(t₀)`; `omitted` from GB1 and `es` from `construct_entries` (needs `b.initial ∈ goodInitial`, `0 ≤ len ≤ H`);
the cap for all `t` by `cap_induction` (step = `capped_bounds` part (i)) and `cap_all_times`, then part (ii) of `capped_bounds`; no time bootstrap, ties are handled by the list order through `EntryTraceValid.cut`.
Note `t₁ ≤ stopTime` implies `t₀ ≤ stopTime`.  Since 2026-12-24 this statement is the PROJECTION of `growing_block_test_full` (GB7): the construction is done once there. [~10 lines from GB7] -/
theorem growing_block_test_assembly (δ σ T pad Cdata cdata B : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) :
    ∃ C c γ C₀ Cstar : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ 0 < C₀ ∧ 0 < Cstar ∧
      ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ t₁ : ℝ, t₀ ∈ Icc 0 T → t₁ ∈ Icc t₀ T → t₁-t₀ ≤ blockH N →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₁ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N), ∃ es : List (GroupEntry N),
            let b : PhysicalBlock N :=
              ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
            EntryTraceValid b es ∧
            ∀ t ∈ Icc 0 b.len,
              (blockActive b es t).card ≤ blockBudget b ∧
              mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
                C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  sorry

/-- (GB7) `growing_block_test_full` (NEW, chief's decision 2026-12-24): the library theorem `growing_block_test` with `Cfar > 0` among the constants and two extra conclusions about the SAME `omitted` and `es`,
exactly the fields `groups` and `balls` of `BlockTestSplit.LWCtx`.  `growing_block_test` is a projection of it; `large_work_test_assembly` uses it (with `block_work_comparison`) directly, no second construction.
Proof: GB6 (`launch_event_transfer`, `construct_entries`, `capped_bounds`, `cap_induction`, `cap_all_times`): the two extra conclusions are the properties of `launch_event_transfer` used as hypotheses of `capped_bounds`
(`groups` from the launch set `initialBlockSet`: `∀ i ∉ initialBlockSet b, (launchGroup …).card ≤ m₀`, part of `initialExceptional` in `launch_group_test`; `balls` is the last clause of `launch_event_transfer`, with `blockInitial b = particleFlow δ σ t₀ Z`).  [~20 lines on top of GB6] -/
theorem growing_block_test_full (δ σ T pad Cdata cdata B : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) :
    ∃ C c γ C₀ Cstar Cfar : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ 0 < C₀ ∧ 0 < Cstar ∧ 0 < Cfar ∧
      ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ t₁ : ℝ, t₀ ∈ Icc 0 T → t₁ ∈ Icc t₀ T → t₁-t₀ ≤ blockH N →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₁ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N), ∃ es : List (GroupEntry N),
            let b : PhysicalBlock N :=
              ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
            EntryTraceValid b es ∧
            (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) ∧
            (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
              ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) ∧
            ∀ t ∈ Icc 0 b.len,
              (blockActive b es t).card ≤ blockBudget b ∧
              mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
                C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  sorry

end PartGB

/-! ## Part LW. `large_work_test` (B9) -/

section PartLW

/-- (LW1) Correction 2026-12-24 (auditor, accepted): the count is `≤ (2T+2)/H` (a block holds `⌊H/ℓ⌋` steps and may be shorter than `H` by almost `ℓ`, so `T/H+2` is false in general); route in `BlockEndSplit.lean` (LE1). Deterministic block partition of the step list (paper l.1073): for `t ≤ T`, `shortIntervals tuning N t` is the concatenation of at most `T/H + 2` nonempty blocks (lists of consecutive steps), each of total length `≤ H` (take `⌊H/stepLength⌋ ≥ 1` steps per block; `stepLength ≤ D ≤ H`), consecutive. [~50 lines] -/
theorem block_partition (tuning : StepTuning) (ht : tuning.Valid) (T : ℝ) (hT : 0 ≤ T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T, ∃ blocks : List (List (ℝ × ℝ)),
      blocks.flatten = shortIntervals tuning N t ∧ (blocks.length:ℝ) ≤ (2*T+2)/blockH N ∧
      ∀ β ∈ blocks, β ≠ [] ∧ (β.getLast?.getD (0,0)).2-(β.head?.getD (0,0)).1 ≤ blockH N := by
  sorry

/-- (LW2) Per-block comparison (paper l.1408-1423, deterministic given the good block of `growing_block_test_full`): for a block `b = (t₀, len)` made of the steps `β` (a chain of `shortIntervals`: first step starts at `t₀`, last step ends at `t₀ + len`), with the capped trace `es` and `k = blockBudget b`:
`|∑_{ab ∈ β} largeStepWork χ ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ - blockSigned b es len (score)| ≤ C L^K (Y + k² D H + (H/D) k (s² + sD + s³/W))`, `Y := mixedImpulse b es len`.
Route: far pairs cost `C k² D H`; near pairs of `B` lie in one component, so the difference is the work of small components meeting `B` (`small_component_work`); labels of large components outside `B` are in marked regular groups (`regularCrossWork`, `projected_virial` inside the group); mixed pairs cost `≤ C Y`.
Correction 2026-12-24 (auditor, accepted by the chief; the corrected statement is `BlockTestSplit.block_work_comparison`, with the split of the proof in `BlockTestSplit.lean`, Part LW): (1) hypothesis `t₀ + len ≤ T` added (the score is controlled only on the padded window);
(2) `β.IsChain (fun p q => p.2 = q.1)` added (without consecutive steps some steps would be missing from `largeWork`; it follows from `block_partition`, whose blocks are infixes of the flatten of `shortIntervals`);
(3) the launch properties of the block are hypotheses (`groups`, `balls` with a given `Cfar > 0`): `goodInitial` carries no geometry, and without the far-row bound a small component meeting `B` can have an arbitrarily large exterior impulse; they are supplied by `growing_block_test_full`;
(4) the right side has the factor `(logScale N)^K` (`regular_crossing` has `C L^K s²`; `large_work_test_assembly` absorbs it). -/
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

/-- (LW3) Assembly of `large_work_test` (statement copied): per `t ∈ mesh` (`≤ N^meshPower` times) apply `growing_block_test_full` (GB7; constants `C c γ C₀ Cstar Cfar m₀` fixed first) to each block of `block_partition` (`≤ T/H+2` blocks, `t₀, t₁` on the step grid), union bound over `≤ N^{meshPower}(T/H+2) ≤ N^{meshPower+1}` blocks via `transferred_tests`-style absorption
(the exceptional sets of GB7 have probability `C exp(-c p)`; `stop_grid_absorb`), then `block_work_comparison` (LW2, with `m₀, C₀, Cstar, Cfar, Csize` and the fields `groups`, `balls`, `EntryTraceValid`, `cap` given by GB7 for the SAME `omitted`, `es`; `t₀+len ≤ t ≤ T`, `β` an infix of `shortIntervals`, hence a chain) per block; `largeWork = ∑_{blocks} ∑_{ab ∈ block} largeStepWork` (`block_partition`, `flatten`). Then
`|largeWork| ≤ ∑_{blocks} (|blockSigned b es len| + C L^K (Y + k²DH + (H/D)k(s²+sD+s³/W)))`, `|blockSigned| + Y ≤ C p H N^{-γ}` (GB7 at `t = len`).
Powers (checked, `L = logScale N`, `p = N^{1/6-δ/8}`, `k = ⌈Cstar p⌉ ≤ 2 Cstar p`, `D = N^{-1/3}`, `H = N^{-1/6}`, `s² = N^{-1/3-δ}`, `W = N^{-1/12-δ/100}`, number of blocks `≤ T/H+2 ≤ (T+2)/H`):
`(T+2)/H · C L^K p H N^{-γ} = C L^K p N^{-γ}`; `(T+2)/H · k² D H = (T+2) k² D ≤ C p² D = C N^{-δ/4}`, which is `≤ p N^{-1/6}` (`p D = N^{-1/6-δ/8}`);
`(T+2)/H · (H/D) k (s²+sD+s³/W) = (T+2) k (s²/D + s + s³/(WD)) ≤ C p (N^{-δ} + N^{-1/6-δ/2} + N^{-1/12-1.49δ}) ≤ C p N^{-δ}`.
So `|largeWork| ≤ C L^K p N^{-γ}` and `L^K ≤ N^{γ/2}` for `N ≥ N₀`: `γ' = γ/2`. `Csize` enters only through `block_work_comparison`; the final `C c γ` are chosen after `Csize, B, meshPower`. [~80 lines] -/
theorem large_work_test_assembly (δ σ T pad Cdata cdata B Csize : ℝ) (meshPower : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) (hsize : 0 < Csize) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower → (∀ t ∈ mesh, t ∈ Icc 0 T) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
        (∀ ab ∈ shortIntervals tuning N t,
          ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
            Csize*likelihoodScale δ N) →
        |largeWork χ δ σ t tuning f φ Z| ≤ C*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  sorry

end PartLW

end RepulsiveChaos.BlocksProofs
