module

public import RieszChaos.ProofsB.Cut.TrpIncidentLabels

@[expose] public section

namespace RieszChaos.ProofsB

open Finset

/-- The two predicted edges and the switch at the selected satellite cover
all four labels. -/
theorem cut_triple_four_retained_switch {N : ℕ} (a b : CutTripleIndex N)
    (hd : ¬cut_triple_same_prediction a b) (hc : cut_six_count (a,b) = 4) :
    let P : Finset (Fin N) := {a.i,a.j,b.i,b.j}
    (insert a.k P).card = 4 ∨ (insert b.k P).card = 4 := by
  intro P
  let U := insert a.k (insert b.k P)
  have hU : U.card = 4 := by
    have he : U = ({a.i,a.j,a.k} : Finset (Fin N)) ∪ {b.i,b.j,b.k} := by
      ext x
      simp only [U,P,mem_insert,mem_singleton,mem_union]
      constructor
      · rintro (h | h | h | h | h | h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rintro ((h | h | h) | (h | h | h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inl h)
    rw [he, ← cut_triple_labels_union]
    exact hc
  have hU' : U = insert b.k (insert a.k P) := insert_comm _ _ _
  have hAS : (insert a.k P).card ≤ 4 := by
    rw [← hU,hU']; exact card_le_card (subset_insert _ _)
  have hBS : (insert b.k P).card ≤ 4 := by
    rw [← hU]; exact card_le_card (subset_insert _ _)
  have hp : 3 ≤ P.card := by
    have hb : b.i ∉ ({a.i,a.j} : Finset (Fin N)) ∨ b.j ∉ ({a.i,a.j} : Finset (Fin N)) := by
      by_contra! hn
      simp only [mem_insert, mem_singleton] at hn
      obtain ⟨hi,hj⟩ := hn
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact b.hij (hi.trans hj.symm)
      · exact hd (Or.inl ⟨hi,hj⟩)
      · exact hd (Or.inr ⟨hi,hj⟩)
      · exact b.hij (hi.trans hj.symm)
    rcases hb with hb | hb
    · have h : (insert b.i ({a.i,a.j} : Finset (Fin N))) ⊆ P := by
        intro x hx
        simp only [P, mem_insert, mem_singleton] at *
        rcases hx with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      simpa [card_insert_of_notMem hb,a.hij] using card_le_card h
    · have h : (insert b.j ({a.i,a.j} : Finset (Fin N))) ⊆ P := by
        intro x hx
        simp only [P, mem_insert, mem_singleton] at *
        rcases hx with h | h | h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      simpa [card_insert_of_notMem hb,a.hij] using card_le_card h
  by_cases ha : a.k ∈ P
  · by_cases hb : b.k ∈ P
    · left
      simpa [U,insert_eq_of_mem ha,insert_eq_of_mem hb] using hU
    · right
      rw [card_insert_of_notMem hb] at hBS ⊢
      omega
  · left
    rw [card_insert_of_notMem ha] at hAS ⊢
    omega

end RieszChaos.ProofsB
