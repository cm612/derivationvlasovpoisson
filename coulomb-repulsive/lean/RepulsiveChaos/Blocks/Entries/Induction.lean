module
public import RepulsiveChaos.Blocks.Truncate

/-! The induction on the number of entries which bounds the size of the active set (blueprint
BLOCKS-PROOFS, GB2a-c). Ties are handled by the order of the list. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter Topology

theorem activePrefix_card_succ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (l : ℕ) (hl : l < es.length) :
    (activePrefix b (es.take (l+1))).card ≤ (activePrefix b (es.take l)).card + es[l].labels.card := by
  unfold activePrefix
  rw [List.take_succ_eq_append_getElem hl, List.map_append, List.foldl_append]
  exact Finset.card_union_le _ _

theorem cap_induction {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (m₀ K : ℕ)
    (hent : ∀ e ∈ es, e.labels.card ≤ m₀) (h0 : (initialBlockSet b).card ≤ K)
    (hstep : ∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ K → (activePrefix b (es.take l)).card+m₀ ≤ K) :
    ∀ l, l ≤ es.length → (activePrefix b (es.take l)).card ≤ K := by
  intro l
  induction l with
  | zero => intro _; simpa [activePrefix] using h0
  | succ l ih =>
    intro hl
    have hl' : l < es.length := hl
    have h1 := activePrefix_card_succ b es l hl'
    have h2 := hent _ (List.getElem_mem hl')
    have h3 := hstep l hl' (ih hl'.le)
    omega

/-- In a list sorted by time the entries up to `t` form an initial segment. -/
theorem filter_time_eq_take {N : ℕ} (t : ℝ) (es : List (GroupEntry N))
    (hs : es.Pairwise fun e e' => e.time ≤ e'.time) :
    ∃ l, l ≤ es.length ∧ es.filter (fun e => decide (e.time ≤ t)) = es.take l := by
  induction es with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons e es ih =>
    rw [List.pairwise_cons] at hs
    by_cases he : e.time ≤ t
    · obtain ⟨l, hl, h⟩ := ih hs.2
      exact ⟨l+1, by simpa using hl, by simp [List.filter_cons, he, h]⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [List.take_zero, List.filter_eq_nil_iff]
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · simpa using he
      · simpa using (not_le.1 he).trans_le (hs.1 a ha)

/-- The entry times of a valid trace are sorted. -/
theorem EntryTraceValid.sorted {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)}
    (h : EntryTraceValid b es) : es.Pairwise fun e e' => e.time ≤ e'.time := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact (h.1 j hj).2.2.2.2.1 i hij hi

theorem cap_all_times {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (K : ℕ)
    (h : ∀ l, l ≤ es.length → (activePrefix b (es.take l)).card ≤ K) : ∀ t, (blockActive b es t).card ≤ K := by
  intro t
  obtain ⟨l, hl, hf⟩ := filter_time_eq_take t es hes.sorted
  unfold blockActive
  rw [hf]
  exact h l hl

end RepulsiveChaos
