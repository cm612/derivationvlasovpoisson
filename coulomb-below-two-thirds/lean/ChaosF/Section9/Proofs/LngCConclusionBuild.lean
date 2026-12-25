module

public import ChaosF.Section9.Proofs.LngALocal

/-! Construct the forest of entries from roots and chronological trigger groups. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest)
open S9 Set Classical

private lemma lngC_conc_connected {N : ℕ} (D : Block N) (i : Fin N) :
    ((linkG D).induce (grp D i : Set (Fin N))).Connected := by
  have he : (grp D i : Set (Fin N)) = ((linkG D).connectedComponentMk i).supp := by
    ext j
    simp only [S9.grp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      SimpleGraph.ConnectedComponent.supp, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [he]
  exact (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp _).1

private lemma lngC_conc_before {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (x : Fin N) :
    x ∈ before D H n ↔ x ∈ D.O ∨ ∃ i, i < n ∧ i < H.len ∧ x ∈ grp D (H.rep i) := by
  simp only [before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, lt_min_iff]
  tauto

private lemma lngC_conc_entered {N : ℕ} (D : Block N) (H : Entries N) (Q : ℕ → Prop)
    (n : ℕ) (x : Fin N) :
    x ∈ enteredBy D H Q n ↔ ∃ i, i < n ∧ i < H.len ∧ Q i ∧ x ∈ grp D (H.rep i) := by
  simp only [enteredBy, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, lt_min_iff]
  constructor
  · rintro ⟨i, ⟨⟨h₁, h₂⟩, hq⟩, hx⟩
    exact ⟨i, h₁, h₂, hq, hx⟩
  · rintro ⟨i, h₁, h₂, hq, hx⟩
    exact ⟨i, ⟨⟨h₁, h₂⟩, hq⟩, hx⟩

private lemma lngC_conc_disjoint {N : ℕ} (D : Block N) (H : Entries N) (hH : IsHistory D H)
    (hO : Closed D D.O) {a b : ℕ} (ha : a < H.len) (hb : b < H.len) (hab : a ≠ b) :
    Disjoint (grp D (H.rep a)) (grp D (H.rep b)) := by
  refine Finset.disjoint_left.2 fun x hxa hxb => ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact lngA_grp_before_disjoint D H hO (hH.new b hb) hxb
      ((lngC_conc_before D H b x).2 (Or.inr ⟨a, h, ha, hxa⟩))
  · exact lngA_grp_before_disjoint D H hO (hH.new a ha) hxa
      ((lngC_conc_before D H a x).2 (Or.inr ⟨b, h, hb, hxb⟩))

/-- Build the forest in entry order, treating omitted, marked, encounter and exceptional groups as roots. -/
theorem lngC_conc_build {N : ℕ} (P : Pm) (D : Block N) (H : Entries N) (hH : IsHistory D H)
    (hO : Closed D D.O) (lists : Finset (VisitTest × ℝ)) (Ex : Finset (Fin N)) (Aux : Finset Pos)
    (n : ℕ) (hn : n ≤ H.len) (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀)
    (hAux : ∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m)
    (hpush : ∀ i < H.len, i < n → ByTrigger D H i → grp D (H.rep i) ⊆ Ex ∨
      ∃ j ∈ grp D (H.rep i), ∃ v, Qual P D lists j v ∧
        (v ∈ Aux ∨ ∃ l ∈ before D H i, v = (D.γ 0 l).2)) :
    ∃ (n' : ℕ) (T : Fin n' → Finset (Fin N)) (R : Finset (Fin N)),
      IsBuilt P D lists (before D H n) R Aux T ∧
        R ⊆ D.O ∪ enteredBy D H (ByMark D H) n ∪ enteredBy D H (ByEncounter D H) n ∪ Ex := by
  let s := (Finset.range n).filter (fun i => ByTrigger D H i ∧ ¬ grp D (H.rep i) ⊆ Ex)
  have hs (i : ℕ) : i ∈ s ↔ i < n ∧ ByTrigger D H i ∧ ¬ grp D (H.rep i) ⊆ Ex := by
    simp only [s, Finset.mem_filter, Finset.mem_range]
  let e := s.orderEmbOfFin rfl
  have hem (j : Fin s.card) : e j ∈ s := Finset.orderEmbOfFin_mem s rfl j
  have hen (j : Fin s.card) : e j < n := ((hs _).1 (hem j)).1
  have hel (j : Fin s.card) : e j < H.len := (hen j).trans_le hn
  have hsidx {i : ℕ} (hi : i ∈ s) : ∃ j : Fin s.card, e j = i := by
    have hr : i ∈ Set.range e := by
      rw [show e = s.orderEmbOfFin rfl from rfl, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 hi
    exact hr
  let R := D.O ∪ enteredBy D H (fun i => i ∉ s) n
  let T (j : Fin s.card) := grp D (H.rep (e j))
  have hR (x : Fin N) : x ∈ R ↔ x ∈ D.O ∨ ∃ i, i < n ∧ i < H.len ∧ i ∉ s ∧ x ∈ grp D (H.rep i) := by
    simp only [R, Finset.mem_union, lngC_conc_entered]
  have hput {i : ℕ} {x : Fin N} (hin : i < n) (hix : x ∈ grp D (H.rep i)) :
      x ∈ R ∨ ∃ j : Fin s.card, e j = i ∧ x ∈ T j := by
    by_cases hi : i ∈ s
    · obtain ⟨j, hj⟩ := hsidx hi
      exact Or.inr ⟨j, hj, by simpa only [T, hj] using hix⟩
    · exact Or.inl ((hR x).2 (Or.inr ⟨i, hin, hin.trans_le hn, hi, hix⟩))
  refine ⟨s.card, T, R, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hAux, ?_⟩
    · ext x
      constructor
      · intro hx
        rcases (lngC_conc_before D H n x).1 hx with h | ⟨i, hi, _, hix⟩
        · exact Finset.mem_union_left _ ((hR x).2 (Or.inl h))
        · rcases hput hi hix with h | ⟨j, _, hj⟩
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩)
      · intro hx
        apply (lngC_conc_before D H n x).2
        rcases Finset.mem_union.1 hx with h | h
        · rcases (hR x).1 h with ho | ⟨i, hi, hil, _, hix⟩
          · exact Or.inl ho
          · exact Or.inr ⟨i, hi, hil, hix⟩
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 h
          exact Or.inr ⟨e j, hen j, hel j, hj⟩
    · constructor
      · intro j
        refine Finset.disjoint_left.2 fun x hx hj => ?_
        rcases (hR x).1 hx with ho | ⟨i, _, hil, his, hix⟩
        · exact lngA_grp_before_disjoint D H hO (hH.new _ (hel j)) hj
            ((lngC_conc_before D H _ x).2 (Or.inl ho))
        · have hne : i ≠ e j := fun h => his (h.symm ▸ hem j)
          exact Finset.disjoint_left.1 (lngC_conc_disjoint D H hH hO hil (hel j) hne) hix hj
      · intro j k hjk
        exact lngC_conc_disjoint D H hH hO (hel j) (hel k) (e.injective.ne hjk)
    · intro j
      have hnot : H.rep (e j) ∉ D.O := fun ho =>
        hH.new _ (hel j) ((lngC_conc_before D H _ _).2 (Or.inl ho))
      exact ⟨⟨_, lngA_grp_self D _⟩, hsize _ hnot, lngC_conc_connected D _⟩
    · intro j
      have hj := (hs _).1 (hem j)
      rcases hpush (e j) (hel j) (hen j) hj.2.1 with hex | ⟨i, hi, v, hv, hpar⟩
      · exact (hj.2.2 hex).elim
      · refine ⟨i, hi, v, hv, ?_⟩
        rcases hpar with ha | ⟨x, hx, hvel⟩
        · exact Or.inl ha
        · right
          rcases (lngC_conc_before D H (e j) x).1 hx with ho | ⟨i', hi', _, hix⟩
          · exact Or.inl ⟨x, (hR x).2 (Or.inl ho), hvel⟩
          · rcases hput (hi'.trans (hen j)) hix with h | ⟨k, hk, hxk⟩
            · exact Or.inl ⟨x, h, hvel⟩
            · exact Or.inr ⟨k, e.lt_iff_lt.1 (hk.symm ▸ hi'), x, hxk, hvel⟩
  · intro x hx
    rcases (hR x).1 hx with ho | ⟨i, hin, hil, his, hix⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ho))
    · by_cases hm : ByMark D H i
      · have h := (lngC_conc_entered D H (ByMark D H) n x).2 ⟨i, hin, hil, hm, hix⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · by_cases ht : ByTrigger D H i
        · have hex : grp D (H.rep i) ⊆ Ex := by
            by_contra h
            exact his ((hs i).2 ⟨hin, ht, h⟩)
          exact Finset.mem_union_right _ (hex hix)
        · have h := (lngC_conc_entered D H (ByEncounter D H) n x).2 ⟨i, hin, hil, ⟨hm, ht⟩, hix⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ h)

end ChaosF.Proofs
