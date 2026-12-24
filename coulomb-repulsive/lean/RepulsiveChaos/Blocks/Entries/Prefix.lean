module
public import RepulsiveChaos.Blocks.Entries.Basic

/-! Prefix traces of entries (blueprint BLOCKS-PROOFS, Part EN): the first conjunct of
`EntryTraceValid`, as a predicate `PrefixTrace`, its one-step form `PrefixStep`, and the list lemmas
used by the recursion of `construct_entries`. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter Topology

/-- The first conjunct of `EntryTraceValid`: ordered, disjoint whole groups, each at its first trigger time. -/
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

/-- One step of a prefix trace: the entry `e` may be appended after the list `pre`. -/
def PrefixStep {N : ℕ} (b : PhysicalBlock N) (pre : List (GroupEntry N)) (e : GroupEntry N) : Prop :=
  e.time ∈ Icc 0 b.len ∧ Disjoint (activePrefix b pre) e.labels ∧
    e.labels = launchGroup b.δ (blockInitial b) (causeLabel e.cause) ∧
    entryTriggered b (activePrefix b pre) e.time e.cause ∧
    (∀ x ∈ pre, x.time ≤ e.time) ∧
    (∀ v ∈ Ico (lastEntryTime pre) e.time, ∀ cause, ¬ entryTriggered b (activePrefix b pre) v cause)

/-- A set of labels closed under the launch relation. -/
def LaunchClosed {N : ℕ} (δ : ℝ) (Z : Config N) (S : Finset (Fin N)) : Prop :=
  ∀ k ∈ S, ∀ k', sameLaunchGroup δ Z k k' → k' ∈ S

theorem lastEntryTime_cases {N : ℕ} (l : List (GroupEntry N)) :
    lastEntryTime l = 0 ∨ ∃ y ∈ l, lastEntryTime l = y.time := by
  unfold lastEntryTime
  cases hl : l.getLast? with
  | none => left; simp
  | some y =>
    right
    exact ⟨y, List.mem_of_getLast? hl, by simp⟩

theorem lastEntryTime_take_eq {N : ℕ} (es : List (GroupEntry N)) (l : ℕ) :
    lastEntryTime (es.take l) = if l = 0 then 0 else (es.take l).getLast?.map
      GroupEntry.time |>.getD 0 := by
  by_cases hl : l = 0
  · simp [hl, lastEntryTime]
  · rw [if_neg hl]
    rfl

/-- The prefix trace property, step by step. -/
theorem prefixTrace_iff_steps {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) :
    PrefixTrace b es ↔ ∀ l (hl : l < es.length), PrefixStep b (es.take l) es[l] := by
  constructor
  · intro h l hl
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h l hl
    refine ⟨c1, c2, c3, c4, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      have hjl : j < l := lt_of_lt_of_le hj (by rw [List.length_take]; exact min_le_left _ _)
      rw [List.getElem_take]
      exact c5 j hjl (hjl.trans hl)
    · rw [lastEntryTime_take_eq]
      exact c6
  · intro h l hl
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h l hl
    refine ⟨c1, c2, c3, c4, ?_, ?_⟩
    · intro j hj hj'
      have hmem : es[j] ∈ es.take l := by
        refine List.mem_iff_getElem.2 ⟨j, by simp [hj, hj'], ?_⟩
        simp
      exact c5 _ hmem
    · rw [← lastEntryTime_take_eq]
      exact c6

/-- Appending one entry. -/
theorem prefixTrace_snoc {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (e : GroupEntry N) :
    PrefixTrace b (es ++ [e]) ↔ PrefixTrace b es ∧ PrefixStep b es e := by
  rw [prefixTrace_iff_steps, prefixTrace_iff_steps]
  constructor
  · intro h
    refine ⟨fun l hl => ?_, ?_⟩
    · have hl' : l < (es ++ [e]).length := by simp; omega
      have := h l hl'
      rwa [List.take_append_of_le_length hl.le, List.getElem_append_left hl] at this
    · have := h es.length (by simp)
      simpa using this
  · rintro ⟨h1, h2⟩ l hl
    rcases Nat.lt_or_ge l es.length with hlt | hge
    · have := h1 l hlt
      rwa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    · have hleq : l = es.length := by simp at hl; omega
      subst hleq
      simpa using h2

theorem mem_activePrefix_iff {N : ℕ} (b : PhysicalBlock N) (L : List (GroupEntry N)) (x : Fin N) :
    x ∈ activePrefix b L ↔ x ∈ initialBlockSet b ∨ ∃ e ∈ L, x ∈ e.labels := by
  have key : ∀ (L : List (GroupEntry N)) (A : Finset (Fin N)),
      x ∈ (L.map GroupEntry.labels).foldl (· ∪ ·) A ↔ x ∈ A ∨ ∃ e ∈ L, x ∈ e.labels := by
    intro L
    induction L with
    | nil => intro A; simp
    | cons e L ih =>
      intro A
      simp only [List.map_cons, List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      tauto
  unfold activePrefix
  exact key L _

theorem activePrefix_subset_of_mem {N : ℕ} (b : PhysicalBlock N) {L L' : List (GroupEntry N)}
    (h : ∀ x ∈ L, x ∈ L') : activePrefix b L ⊆ activePrefix b L' := by
  intro x hx
  rw [mem_activePrefix_iff] at hx ⊢
  rcases hx with hx | ⟨e, he, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨e, h e he, hx⟩

theorem causeLabel_mem_launchGroup {N : ℕ} (δ : ℝ) (Z : Config N) (c : EntryCause N) :
    causeLabel c ∈ launchGroup δ Z (causeLabel c) := by
  simp only [launchGroup, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

/-- The active set of a prefix trace is a union of whole launch groups. -/
theorem activePrefix_launchClosed {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (h : PrefixTrace b es) : LaunchClosed b.δ (blockInitial b) (activePrefix b es) := by
  intro k hk k' hkk'
  rw [mem_activePrefix_iff] at hk ⊢
  rcases hk with hk | ⟨e, he, hk⟩
  · exact Or.inl (initialBlockSet_union_of_groups b k k' hk hkk')
  · right
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨-, -, hlab, -, -, -⟩ := (prefixTrace_iff_steps b es).1 h l hl
    refine ⟨es[l], he, ?_⟩
    rw [hlab] at hk ⊢
    simp only [launchGroup, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (sameLaunchGroup_equivalence _ _).trans hk hkk'

theorem disjoint_launchGroup_of_closed {N : ℕ} (δ : ℝ) (Z : Config N) (S : Finset (Fin N))
    (hS : LaunchClosed δ Z S) (j : Fin N) (hj : j ∉ S) : Disjoint S (launchGroup δ Z j) := by
  rw [Finset.disjoint_left]
  intro k hk hkj
  simp only [launchGroup, Finset.mem_filter, Finset.mem_univ, true_and] at hkj
  exact hj (hS k hk j ((sameLaunchGroup_equivalence δ Z).symm hkj))

theorem causeLabel_not_mem_of_triggered {N : ℕ} (b : PhysicalBlock N) (B : Finset (Fin N)) (u : ℝ)
    (c : EntryCause N) (hc : entryTriggered b B u c) : causeLabel c ∉ B := by
  cases c with
  | velocity j =>
    simp only [entryTriggered] at hc
    exact hc.1
  | encounter i j =>
    simp only [entryTriggered] at hc
    exact hc.2.1

instance entryCause_finite (N : ℕ) : Finite (EntryCause N) := by
  refine Finite.of_surjective (fun x : Fin N ⊕ (Fin N × Fin N) => match x with
    | .inl j => EntryCause.velocity j
    | .inr p => EntryCause.encounter p.1 p.2) ?_
  intro c
  cases c with
  | velocity j => exact ⟨.inl j, rfl⟩
  | encounter i j => exact ⟨.inr (i, j), rfl⟩

theorem lastEntryTime_nonneg_of_mem {N : ℕ} (es : List (GroupEntry N)) (hm : ∀ x ∈ es, 0 ≤ x.time) :
    0 ≤ lastEntryTime es := by
  rcases lastEntryTime_cases es with h | ⟨y, hy, h⟩
  · rw [h]
  · rw [h]
    exact hm y hy

theorem lastEntryTime_le_of_mem {N : ℕ} (es : List (GroupEntry N)) {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ x ∈ es, x.time ≤ t) : lastEntryTime es ≤ t := by
  rcases lastEntryTime_cases es with h | ⟨y, hy, h⟩
  · rw [h]; exact ht
  · rw [h]
    exact hm y hy

/-- The entries of a prefix trace are sorted by time. -/
theorem prefixTrace_sorted {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (h : PrefixTrace b es) : es.Pairwise (fun e e' => e.time ≤ e'.time) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  obtain ⟨-, -, -, -, h5, -⟩ := (prefixTrace_iff_steps b es).1 h j hj
  refine h5 es[i] (List.mem_iff_getElem.2 ⟨i, by simp [hij, hi], by rw [List.getElem_take]⟩)

/-- Times of entries of a prefix trace lie in `[0, len]`. -/
theorem prefixTrace_mem_time {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (h : PrefixTrace b es) : ∀ x ∈ es, x.time ∈ Icc 0 b.len := by
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨c1, -⟩ := (prefixTrace_iff_steps b es).1 h l hl
  exact c1

/-- Splitting a time-sorted list at a time `u`. -/
theorem time_split_filter {N : ℕ} (u : ℝ) : ∀ (es : List (GroupEntry N)),
    es.Pairwise (fun e e' => e.time ≤ e'.time) → ∃ k ≤ es.length,
    (∀ e ∈ es.take k, e.time ≤ u) ∧ (∀ e ∈ es.drop k, u < e.time) ∧
    es.filter (fun e => decide (e.time ≤ u)) = es.take k := by
  intro es
  induction es with
  | nil => intro _; exact ⟨0, le_rfl, by simp, by simp, by simp⟩
  | cons x es ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    by_cases hx : x.time ≤ u
    · obtain ⟨k, hk, h1, h2, h3⟩ := ih hp.2
      refine ⟨k+1, by simpa using hk, ?_, ?_, ?_⟩
      · intro e he
        rw [List.take_succ_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact hx
        · exact h1 e he
      · simpa [List.drop_succ_cons] using h2
      · rw [List.filter_cons_of_pos (by simpa using hx), List.take_succ_cons, h3]
    · refine ⟨0, Nat.zero_le _, by simp, ?_, ?_⟩
      · intro e he
        rw [List.drop_zero, List.mem_cons] at he
        rcases he with rfl | he
        · exact lt_of_not_ge hx
        · exact (lt_of_not_ge hx).trans_le (hp.1 e he)
      · rw [List.take_zero, List.filter_cons_of_neg (by simpa using hx)]
        apply List.filter_eq_nil_iff.2
        intro e he
        have hlt : u < e.time := (lt_of_not_ge hx).trans_le (hp.1 e he)
        simp only [decide_eq_true_eq, not_le]
        exact hlt

/-- Adding an entry extends the active set by its labels. -/
theorem activePrefix_take_succ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (l : ℕ)
    (hl : l < es.length) :
    activePrefix b (es.take (l+1)) = activePrefix b (es.take l) ∪ es[l].labels := by
  unfold activePrefix
  rw [List.take_succ_eq_append_getElem hl, List.map_append, List.foldl_append]
  simp

/-- In a time-sorted list every entry is at most the last entry time. -/
theorem le_lastEntryTime_of_sorted {N : ℕ} : ∀ (l : List (GroupEntry N)),
    l.Pairwise (fun e e' => e.time ≤ e'.time) → ∀ x ∈ l, x.time ≤ lastEntryTime l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton es' y _ =>
    intro hp x hx
    have hl : lastEntryTime (es' ++ [y]) = y.time := by simp [lastEntryTime]
    rw [hl]
    rw [List.pairwise_append] at hp
    rcases List.mem_append.1 hx with hx | hx
    · exact hp.2.2 x hx y (List.mem_singleton_self y)
    · rw [List.mem_singleton] at hx
      rw [hx]


end RepulsiveChaos
