module
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Blocks.EndgameDefs

/-! Truncation of an entry trace. The paper processes ties one group at a time and lets an
interval end between two additions (tex, `Selection of the particles`): the first `l` entries, seen up to
a time `t` between the entry times `l-1` and `l`, are the trace of the block of length `t`.
All estimates on a block apply to the truncated block, also at simultaneous entries. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter Topology

/-- The block shortened to length `t`. -/
noncomputable def PhysicalBlock.cut {N : ℕ} (b : PhysicalBlock N) (t : ℝ) : PhysicalBlock N :=
  { b with len := t }

theorem blockActive_cut {N : ℕ} (b : PhysicalBlock N) (t u : ℝ) (es : List (GroupEntry N)) :
    blockActive (b.cut t) es u = blockActive b es u := rfl

/-- Before `t` the truncated trace has the same active sets. -/
theorem blockActive_take {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (l : ℕ) (u : ℝ)
    (hd : ∀ e ∈ es.drop l, u < e.time) :
    blockActive b (es.take l) u = blockActive b es u := by
  unfold blockActive
  congr 1
  conv_rhs => rw [← List.take_append_drop l es, List.filter_append]
  have : (es.drop l).filter (fun e => decide (e.time ≤ u)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simpa using hd e he
  rw [this, List.append_nil]

/-- At `t` all entries of the truncated trace are active. -/
theorem blockActive_take_end {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (l : ℕ) (t : ℝ)
    (ht : ∀ e ∈ es.take l, e.time ≤ t) :
    blockActive b (es.take l) t = activePrefix b (es.take l) := by
  unfold blockActive
  rw [List.filter_eq_self.2]
  intro e he
  simpa using ht e he

theorem activePrefix_mono {N : ℕ} (b : PhysicalBlock N) (xs ys : List (GroupEntry N)) :
    activePrefix b xs ⊆ activePrefix b (xs ++ ys) := by
  unfold activePrefix
  rw [List.map_append, List.foldl_append]
  generalize (List.map GroupEntry.labels xs).foldl (· ∪ ·) (initialBlockSet b) = A
  induction ys generalizing A with
  | nil => simp
  | cons y ys ih => simpa using (Finset.subset_union_left).trans (ih (A ∪ y.labels))

/-- **Truncation.** The first `l` entries form a valid trace of the block of length `t`, whenever `t`
lies between the entry times on both sides of the cut; simultaneous entries may be separated. -/
theorem EntryTraceValid.cut {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)}
    (h : EntryTraceValid b es) (hC : 0 ≤ b.C₀ * blockH N) (l : ℕ) {t : ℝ} (ht : t ∈ Icc 0 b.len)
    (hcont : ∀ j, Continuous fun u => (blockPath b u j).2)
    (h1 : ∀ e ∈ es.take l, e.time ≤ t) (h2 : ∀ e ∈ es.drop l, t ≤ e.time) :
    EntryTraceValid (b.cut t) (es.take l) := by
  obtain ⟨ha, hv, hn⟩ := h
  have hact : ∀ u < t, blockActive b (es.take l) u = blockActive b es u := fun u hu =>
    blockActive_take b es l u fun e he => hu.trans_le (h2 e he)
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have hml : m < l := (List.length_take ▸ hm).trans_le (min_le_left _ _)
    have hme : m < es.length := (List.length_take ▸ hm).trans_le (min_le_right _ _)
    have hget : (es.take l)[m] = es[m] := List.getElem_take
    have htk : (es.take l).take m = es.take m := by rw [List.take_take, min_eq_left hml.le]
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := ha m hme
    have hmem : es[m] ∈ es.take l := by rw [← hget]; exact List.getElem_mem hm
    simp only [hget, htk]
    refine ⟨⟨c1.1, h1 _ hmem⟩, c2, c3, c4, ?_, c6⟩
    intro j hj hj'
    have hje : j < es.length := hj.trans hme
    rw [show (es.take l)[j] = es[j] from List.getElem_take]
    exact c5 j hj hje
  · intro u hu j hj
    change ‖(blockPath b u j).2 - (blockInitial b j).2‖ ≤ b.C₀ * blockH N
    change j ∉ blockActive b (es.take l) u at hj
    have hut : u ≤ t := hu.2
    rcases hut.lt_or_eq with hlt | rfl
    · rw [hact u hlt] at hj
      exact hv u ⟨hu.1, hlt.le.trans ht.2⟩ j hj
    · rcases hu.1.lt_or_eq with h0 | h0
      · have hev : ∀ᶠ w in 𝓝[<] u, ‖(blockPath b w j).2 - (blockInitial b j).2‖ ≤ b.C₀ * blockH N := by
          filter_upwards [Ioo_mem_nhdsLT h0] with w hw
          refine hv w ⟨hw.1.le, hw.2.le.trans ht.2⟩ j ?_
          rw [← hact w hw.2]
          intro hmem
          apply hj
          rw [blockActive_take_end b es l u h1]
          have hsub : blockActive b (es.take l) w ⊆ activePrefix b (es.take l) := by
            unfold blockActive activePrefix
            intro x hx
            have key : ∀ (L : List (GroupEntry N)) (A : Finset (Fin N)),
                ((L.filter (fun e => decide (e.time ≤ w))).map GroupEntry.labels).foldl (· ∪ ·) A ⊆
                  (L.map GroupEntry.labels).foldl (· ∪ ·) A := by
              have mono : ∀ (L : List (Finset (Fin N))) (A B : Finset (Fin N)), A ⊆ B →
                  L.foldl (· ∪ ·) A ⊆ L.foldl (· ∪ ·) B := by
                intro L
                induction L with
                | nil => intro A B h; simpa using h
                | cons y ys ih => intro A B h; exact ih _ _ (Finset.union_subset_union_left h)
              intro L
              induction L with
              | nil => intro A; simp
              | cons y ys ih =>
                intro A
                by_cases hy : y.time ≤ w
                · simpa [List.filter_cons, hy] using ih (A ∪ y.labels)
                · simp only [List.filter_cons, hy, decide_false, Bool.false_eq_true, if_false,
                    List.map_cons, List.foldl_cons]
                  exact (ih A).trans (mono _ _ _ Finset.subset_union_left)
            exact key _ _ hx
          exact hsub hmem
        have hlim : Tendsto (fun w => ‖(blockPath b w j).2 - (blockInitial b j).2‖) (𝓝[<] u)
            (𝓝 ‖(blockPath b u j).2 - (blockInitial b j).2‖) :=
          (((hcont j).sub continuous_const).norm.tendsto u).mono_left nhdsWithin_le_nhds
        exact le_of_tendsto hlim hev
      · rw [← h0]
        simpa [blockInitial] using hC
  · intro u hu cause
    have hlt : u < t := hu.2
    have := hn u ⟨hu.1, hlt.trans_le ht.2⟩ cause
    rw [← hact u hlt] at this
    exact this

end RepulsiveChaos
