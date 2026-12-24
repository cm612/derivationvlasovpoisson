module
public import RepulsiveChaos.Blocks.Entries.Prefix

/-! Recursion step of `construct_entries` (blueprint BLOCKS-PROOFS, EN6, EN7, EN9): the first trigger
after a valid prefix is a legal next entry; the length of a prefix trace is at most `N`; the active sets
are monotone and measurable. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter Topology

/-- (EN6) One step of the recursion. -/
theorem extend_trace {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (_hlen : 0 ≤ b.len)
    (es : List (GroupEntry N)) (h : PrefixTrace b es) :
    (∀ u ∈ Ico (lastEntryTime es) b.len, ∀ cause, ¬ entryTriggered b (activePrefix b es) u cause) ∨
      ∃ e : GroupEntry N, PrefixTrace b (es ++ [e]) := by
  set S : Set ℝ := ⋃ c : EntryCause N, {u | entryTriggered b (activePrefix b es) u c} with hSdef
  have hSc : IsClosed S := isClosed_iUnion_of_finite fun c => trigger_set_closed b hg _ c
  have ha0 : 0 ≤ lastEntryTime es :=
    lastEntryTime_nonneg_of_mem es fun x hx => (prefixTrace_mem_time b es h x hx).1
  by_cases hne : (S ∩ Icc (lastEntryTime es) b.len).Nonempty
  · right
    obtain ⟨u, ⟨huS, huI⟩, hfirst⟩ := exists_first_hit hSc hne
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 huS
    have hc' : entryTriggered b (activePrefix b es) u c := hc
    refine ⟨⟨u, launchGroup b.δ (blockInitial b) (causeLabel c), c⟩, ?_⟩
    rw [prefixTrace_snoc]
    refine ⟨h, ?_⟩
    have hdisj : Disjoint (activePrefix b es) (launchGroup b.δ (blockInitial b) (causeLabel c)) :=
      disjoint_launchGroup_of_closed _ _ _ (activePrefix_launchClosed b es h) _
        (causeLabel_not_mem_of_triggered b _ u c hc')
    unfold PrefixStep
    refine ⟨⟨ha0.trans huI.1, huI.2⟩, hdisj, rfl, hc', ?_, ?_⟩
    · intro x hx
      exact (le_lastEntryTime_of_sorted es (prefixTrace_sorted b es h) x hx).trans huI.1
    · intro v hv cause hcause
      exact hfirst v hv (Set.mem_iUnion.2 ⟨cause, hcause⟩)
  · left
    intro u hu cause hcause
    exact hne ⟨u, Set.mem_iUnion.2 ⟨cause, hcause⟩, Ico_subset_Icc_self hu⟩

/-- (EN7) Length: each entry adds at least one label, so a prefix trace has at most `N` entries. -/
theorem prefixTrace_length_le {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : PrefixTrace b es) :
    es.length ≤ N := by
  have key : ∀ l, l ≤ es.length → l ≤ (activePrefix b (es.take l)).card := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have hl' : l < es.length := hl
      have ih' := ih hl'.le
      obtain ⟨-, hdisj, hlab, -, -, -⟩ := (prefixTrace_iff_steps b es).1 h l hl'
      have hne : es[l].labels.Nonempty := ⟨causeLabel es[l].cause, by
        rw [hlab]; exact causeLabel_mem_launchGroup _ _ _⟩
      rw [activePrefix_take_succ b es l hl', Finset.card_union_of_disjoint hdisj]
      have := Finset.card_pos.2 hne
      omega
  have h1 := key es.length le_rfl
  rw [List.take_length] at h1
  have h2 := Finset.card_le_univ (activePrefix b es)
  rw [Fintype.card_fin] at h2
  omega

/-- Measurability of a finite union of half-lines. -/
theorem measurableSet_exists_list {N : ℕ} (L : List (GroupEntry N)) (Q : GroupEntry N → Prop) :
    MeasurableSet {u : ℝ | ∃ e ∈ L, e.time ≤ u ∧ Q e} := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have : {u : ℝ | ∃ x ∈ e :: L, x.time ≤ u ∧ Q x} =
        {u : ℝ | e.time ≤ u ∧ Q e} ∪ {u : ℝ | ∃ x ∈ L, x.time ≤ u ∧ Q x} := by
      ext u
      simp only [List.mem_cons, Set.mem_setOf_eq, Set.mem_union, exists_eq_or_imp]
    rw [this]
    refine MeasurableSet.union ?_ ih
    by_cases hq : Q e
    · simp only [hq, and_true]
      exact measurableSet_le measurable_const measurable_id
    · simp only [hq, and_false, Set.setOf_false]
      exact MeasurableSet.empty

/-- (EN9) Monotone active sets and measurable sets of times at which a label is active. -/
theorem blockActive_monotone_measurable {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (h : PrefixTrace b es) :
    (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧ (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v) := by
  have hmono : ∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v := by
    intro u v huv
    unfold blockActive
    apply activePrefix_subset_of_mem
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hx.1, decide_eq_true (le_trans (of_decide_eq_true hx.2) huv)⟩
  refine ⟨fun i => ?_, hmono⟩
  have key : ∀ u, i ∈ blockActive b es u ↔
      i ∈ initialBlockSet b ∨ ∃ e ∈ es, e.time ≤ u ∧ i ∈ e.labels := by
    intro u
    unfold blockActive
    rw [mem_activePrefix_iff]
    constructor
    · rintro (hI | ⟨e, he, hi⟩)
      · exact Or.inl hI
      · rw [List.mem_filter] at he
        exact Or.inr ⟨e, he.1, of_decide_eq_true he.2, hi⟩
    · rintro (hI | ⟨e, he, hle, hi⟩)
      · exact Or.inl hI
      · refine Or.inr ⟨e, ?_, hi⟩
        rw [List.mem_filter]
        exact ⟨he, decide_eq_true hle⟩
  have hset : {u | i ∈ blockActive b es u} =
      {u : ℝ | i ∈ initialBlockSet b} ∪ {u : ℝ | ∃ e ∈ es, e.time ≤ u ∧ i ∈ e.labels} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_union, key u]
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.const _) ?_
  have := measurableSet_exists_list es (fun e => i ∈ e.labels)
  exact this

end RepulsiveChaos
