module

public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.ConcCount

/-! # Part F, Section 3: the set `S` of an entry prefix is built from roots and additions (prefix `cc_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The group of a label is a connected induced subgraph. -/
lemma cc_group_connected (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (a : Fin N) :
    ((linkGraph φ t₀ Z).induce (↑(group φ t₀ Z a) : Set (Fin N))).Connected := by
  have hS : (↑(group φ t₀ Z a) : Set (Fin N)) = ((linkGraph φ t₀ Z).connectedComponentMk a).supp := by
    ext j
    simp only [group, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [SimpleGraph.ConnectedComponent.supp, Set.mem_setOf_eq, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [hS]
  exact (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp _).1

section Build
variable (D : Block N) (H : Entries N)

lemma cc_mem_before (n : ℕ) (x : Fin N) :
    x ∈ H.before D n ↔ x ∈ D.O ∨ ∃ i, i < n ∧ i < H.len ∧ x ∈ D.grp (H.rep i) := by
  unfold Entries.before
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, lt_min_iff]
  constructor
  · rintro (h | ⟨i, ⟨h1, h2⟩, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, h1, h2, hx⟩
  · rintro (h | ⟨i, h1, h2, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, ⟨h1, h2⟩, hx⟩

lemma cc_mem_enteredBy (Q : ℕ → Prop) (n : ℕ) (x : Fin N) :
    x ∈ H.enteredBy D Q n ↔ ∃ i, i < n ∧ i < H.len ∧ Q i ∧ x ∈ D.grp (H.rep i) := by
  unfold Entries.enteredBy
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, lt_min_iff]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, hq⟩, hx⟩
    exact ⟨i, h1, h2, hq, hx⟩
  · rintro ⟨i, h1, h2, hq, hx⟩
    exact ⟨i, ⟨⟨h1, h2⟩, hq⟩, hx⟩

lemma cc_type (i : ℕ) : H.ByMark D i ∨ H.ByPush D i ∨ H.ByEncounter D i := by
  by_cases h1 : H.ByMark D i
  · exact Or.inl h1
  · by_cases h2 : H.ByPush D i
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Distinct entries have disjoint groups. -/
lemma cc_entry_disj (hH : H.IsHistory D) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) {a b : ℕ}
    (ha : a < H.len) (hb : b < H.len) (hab : a ≠ b) {x : Fin N}
    (hxa : x ∈ D.grp (H.rep a)) (hxb : x ∈ D.grp (H.rep b)) : False := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hx : x ∈ H.before D b := (cc_mem_before D H b x).2 (Or.inr ⟨a, h, ha, hxa⟩)
    exact cc_grp_before_disj D H b hO (hH.new b hb) hxb hx
  · have hx : x ∈ H.before D a := (cc_mem_before D H a x).2 (Or.inr ⟨b, h, hb, hxb⟩)
    exact cc_grp_before_disj D H a hO (hH.new a ha) hxa hx


/-- The construction of the set `S` before the entry `n` (`H.before n`) from roots and additions: the roots are the omitted labels,
the groups of the mark and encounter entries, and the push groups contained in `Ex`; the additions are the other push groups, in order. -/
theorem cc_build (hH : H.IsHistory D) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (m₀ m : ℕ) (K : ℝ)
    (lists : ℕ → Finset VisitTest) (Ex : Finset (Fin N)) (Aux : Finset Pos) (n : ℕ) (hn : n ≤ H.len)
    (hsize : ∀ i, i ∉ D.O → (D.grp i).card ≤ m₀) (hAux : ∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m)
    (hpush : ∀ i < n, H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
      ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar K (lists l) (D.grp (H.rep i)) v ∧ (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2)) :
    ∃ (n' : ℕ) (T : Fin n' → Finset (Fin N)) (R : Finset (Fin N)), IsBuilt D.φ D.t₀ (D.γ 0) m₀ m K lists (H.before D n) R Aux T ∧
      R ⊆ D.O ∪ H.enteredBy D (H.ByMark D) n ∪ H.enteredBy D (H.ByEncounter D) n ∪ Ex := by
  classical
  set s := (Finset.range n).filter (fun i => H.ByPush D i ∧ ¬ D.grp (H.rep i) ⊆ Ex) with hs
  have hsmem : ∀ i, i ∈ s ↔ i < n ∧ H.ByPush D i ∧ ¬ D.grp (H.rep i) ⊆ Ex := by
    intro i; simp [hs]
  set e := s.orderEmbOfFin rfl with he
  have hemem : ∀ idx, e idx ∈ s := fun idx => Finset.orderEmbOfFin_mem s rfl idx
  set P : Finset (Fin N) := H.enteredBy D (fun i => H.ByPush D i ∧ D.grp (H.rep i) ⊆ Ex) n with hP
  set A := H.enteredBy D (H.ByMark D) n with hA
  set E := H.enteredBy D (H.ByEncounter D) n with hE
  have hPEx : P ⊆ Ex := by
    intro x hx
    obtain ⟨i, _, _, ⟨_, hsub⟩, hxi⟩ := (cc_mem_enteredBy D H _ n x).1 hx
    exact hsub hxi
  have hlt : ∀ idx, e idx < H.len := fun idx => by
    have := ((hsmem _).1 (hemem idx)).1
    omega
  have hltn : ∀ idx, e idx < n := fun idx => ((hsmem _).1 (hemem idx)).1
  -- the labels of a type-`Q` entry differ from the entry `e idx`
  have hdiffA : ∀ idx i, H.ByMark D i → i ≠ e idx := by
    intro idx i hi heq
    subst heq
    exact ((hsmem _).1 (hemem idx)).2.1.1 hi
  have hdiffE : ∀ idx i, H.ByEncounter D i → i ≠ e idx := by
    intro idx i hi heq
    subst heq
    exact hi.2 ((hsmem _).1 (hemem idx)).2.1
  have hdiffP : ∀ idx i, H.ByPush D i → D.grp (H.rep i) ⊆ Ex → i ≠ e idx := by
    intro idx i _ hsub heq
    subst heq
    exact ((hsmem _).1 (hemem idx)).2.2 hsub
  have hRA : ∀ j ∈ A, j ∈ D.O ∪ A ∪ E ∪ P := fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
  have hRE : ∀ j ∈ E, j ∈ D.O ∪ A ∪ E ∪ P := fun j hj => Finset.mem_union_left _ (Finset.mem_union_right _ hj)
  have hRP : ∀ j ∈ P, j ∈ D.O ∪ A ∪ E ∪ P := fun j hj => Finset.mem_union_right _ hj
  have hRO : ∀ j ∈ D.O, j ∈ D.O ∪ A ∪ E ∪ P := fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
  refine ⟨s.card, fun idx => D.grp (H.rep (e idx)), D.O ∪ A ∪ E ∪ P, ?_, ?_⟩
  · refine
      { union := ?_
        disjoint := ?_
        tree := ?_
        aux := fun v hv => hAux v hv
        parent := ?_ }
    · ext x
      constructor
      · intro hx
        rcases (cc_mem_before D H n x).1 hx with hO' | ⟨i, hin, hil, hxi⟩
        · exact Finset.mem_union_left _ (hRO x hO')
        · rcases cc_type D H i with hM | hPu | hEn
          · exact Finset.mem_union_left _ (hRA x ((cc_mem_enteredBy D H _ n x).2 ⟨i, hin, hil, hM, hxi⟩))
          · by_cases hsub : D.grp (H.rep i) ⊆ Ex
            · exact Finset.mem_union_left _ (hRP x ((cc_mem_enteredBy D H _ n x).2 ⟨i, hin, hil, ⟨hPu, hsub⟩, hxi⟩))
            · have hi_s : i ∈ s := (hsmem i).2 ⟨hin, hPu, hsub⟩
              have hi_range : i ∈ Set.range e := by
                rw [he, Finset.range_orderEmbOfFin]
                exact Finset.mem_coe.2 hi_s
              obtain ⟨idx, hidx⟩ := hi_range
              refine Finset.mem_union_right _ ?_
              rw [Finset.mem_biUnion]
              exact ⟨idx, Finset.mem_univ _, by simp only [hidx]; exact hxi⟩
          · exact Finset.mem_union_left _ (hRE x ((cc_mem_enteredBy D H _ n x).2 ⟨i, hin, hil, hEn, hxi⟩))
      · intro hx
        rcases Finset.mem_union.1 hx with hR | hT
        · rcases Finset.mem_union.1 hR with hR' | hP'
          · rcases Finset.mem_union.1 hR' with hR'' | hA'
            · rcases Finset.mem_union.1 hR'' with hO' | hA''
              · exact (cc_mem_before D H n x).2 (Or.inl hO')
              · obtain ⟨i, hin, hil, _, hxi⟩ := (cc_mem_enteredBy D H _ n x).1 hA''
                exact (cc_mem_before D H n x).2 (Or.inr ⟨i, hin, hil, hxi⟩)
            · obtain ⟨i, hin, hil, _, hxi⟩ := (cc_mem_enteredBy D H _ n x).1 hA'
              exact (cc_mem_before D H n x).2 (Or.inr ⟨i, hin, hil, hxi⟩)
          · obtain ⟨i, hin, hil, _, hxi⟩ := (cc_mem_enteredBy D H _ n x).1 hP'
            exact (cc_mem_before D H n x).2 (Or.inr ⟨i, hin, hil, hxi⟩)
        · obtain ⟨idx, _, hxT⟩ := Finset.mem_biUnion.1 hT
          exact (cc_mem_before D H n x).2 (Or.inr ⟨e idx, hltn idx, hlt idx, hxT⟩)
    · constructor
      · intro idx
        apply Finset.disjoint_left.2
        intro x hxR hxT
        rcases Finset.mem_union.1 hxR with hR' | hP'
        · rcases Finset.mem_union.1 hR' with hR'' | hE'
          · rcases Finset.mem_union.1 hR'' with hO' | hA'
            · exact cc_grp_before_disj D H (e idx) hO (hH.new _ (hlt idx)) hxT ((cc_mem_before D H _ x).2 (Or.inl hO'))
            · obtain ⟨i, _, hil, hM, hxi⟩ := (cc_mem_enteredBy D H _ n x).1 hA'
              exact cc_entry_disj D H hH hO hil (hlt idx) (hdiffA idx i hM) hxi hxT
          · obtain ⟨i, _, hil, hEn, hxi⟩ := (cc_mem_enteredBy D H _ n x).1 hE'
            exact cc_entry_disj D H hH hO hil (hlt idx) (hdiffE idx i hEn) hxi hxT
        · obtain ⟨i, _, hil, ⟨hPu, hsub⟩, hxi⟩ := (cc_mem_enteredBy D H _ n x).1 hP'
          exact cc_entry_disj D H hH hO hil (hlt idx) (hdiffP idx i hPu hsub) hxi hxT
      · intro i j hij
        apply Finset.disjoint_left.2
        intro x hxi hxj
        exact cc_entry_disj D H hH hO (hlt i) (hlt j) (e.injective.ne hij) hxi hxj
    · intro idx
      refine ⟨⟨H.rep (e idx), grp_self D _⟩, ?_, cc_group_connected D.φ D.t₀ (D.γ 0) _⟩
      apply hsize
      intro hO'
      exact hH.new _ (hlt idx) ((cc_mem_before D H _ _).2 (Or.inl hO'))
    · intro idx
      have hpi := (hsmem (e idx)).1 (hemem idx)
      rcases hpush (e idx) (hltn idx) hpi.2.1 with hsub | ⟨l, v, hQ, hv⟩
      · exact absurd hsub hpi.2.2
      · refine ⟨l, v, hQ, ?_⟩
        rcases hv with hvA | ⟨j, hjb, hvj⟩
        · exact Or.inl hvA
        · right
          rcases (cc_mem_before D H (e idx) j).1 hjb with hjO | ⟨i', hi'n, hi'l, hji⟩
          · exact Or.inl ⟨j, hRO j hjO, hvj⟩
          · have hi'n' : i' < n := by have := hltn idx; omega
            rcases cc_type D H i' with hM | hPu | hEn
            · exact Or.inl ⟨j, hRA j ((cc_mem_enteredBy D H _ n j).2 ⟨i', hi'n', hi'l, hM, hji⟩), hvj⟩
            · by_cases hsub : D.grp (H.rep i') ⊆ Ex
              · exact Or.inl ⟨j, hRP j ((cc_mem_enteredBy D H _ n j).2 ⟨i', hi'n', hi'l, ⟨hPu, hsub⟩, hji⟩), hvj⟩
              · have hi's : i' ∈ s := (hsmem i').2 ⟨hi'n', hPu, hsub⟩
                have hi_range : i' ∈ Set.range e := by
                  rw [he, Finset.range_orderEmbOfFin]
                  exact Finset.mem_coe.2 hi's
                obtain ⟨idx', hidx'⟩ := hi_range
                have hlt' : idx' < idx := by
                  apply e.lt_iff_lt.1
                  rw [hidx']
                  exact hi'n
                exact Or.inr ⟨idx', hlt', j, by simp only [hidx']; exact hji, hvj⟩
            · exact Or.inl ⟨j, hRE j ((cc_mem_enteredBy D H _ n j).2 ⟨i', hi'n', hi'l, hEn, hji⟩), hvj⟩
  · intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hPEx h)

end Build

end ChaosF.Proofs
