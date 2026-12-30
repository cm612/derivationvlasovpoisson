module

public import RieszChaos.ProofsB.Cut.TripleRows

@[expose] public section

namespace RieszChaos.ProofsB

open Finset

def cut_triple_same_prediction {N : ℕ} (a b : CutTripleIndex N) : Prop :=
  (b.i = a.i ∧ b.j = a.j) ∨ (b.i = a.j ∧ b.j = a.i)

theorem cut_triple_labels_union {N : ℕ} (a b : CutTripleIndex N) :
    univ.image (cut_six_slots (a,b)) =
      ({a.i,a.j,a.k} : Finset (Fin N)) ∪ {b.i,b.j,b.k} := by
  ext j
  simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [cut_six_slots]
  · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩

theorem cut_triple_labels_three {N : ℕ} (a b : CutTripleIndex N)
    (hc : cut_six_count (a,b) = 3) :
    ({a.i,a.j,a.k} : Finset (Fin N)) = {b.i,b.j,b.k} := by
  let A : Finset (Fin N) := {a.i,a.j,a.k}
  let B : Finset (Fin N) := {b.i,b.j,b.k}
  have hA : A.card = 3 := by
    obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp a.hk
    simp [A, a.hij, hi.symm, hj.symm]
  have hB : B.card = 3 := by
    obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp b.hk
    simp [B, b.hij, hi.symm, hj.symm]
  have hU : (A ∪ B).card = 3 := (congrArg card (cut_triple_labels_union a b)).symm.trans hc
  have heA : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by rw [hU, hA])
  have heB : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by rw [hU, hB])
  exact heA.trans heB.symm

theorem cut_triple_three_distinct_predictions {N : ℕ} (a b : CutTripleIndex N)
    (hc : cut_six_count (a,b) = 3) (h : ¬ cut_triple_same_prediction a b) :
    (b.i = a.i ∧ b.j = a.k) ∨ (b.i = a.k ∧ b.j = a.i) ∨
    (b.i = a.j ∧ b.j = a.k) ∨ (b.i = a.k ∧ b.j = a.j) := by
  have he := cut_triple_labels_three a b hc
  have hi : b.i ∈ ({a.i,a.j,a.k} : Finset (Fin N)) := by rw [he]; simp
  have hj : b.j ∈ ({a.i,a.j,a.k} : Finset (Fin N)) := by rw [he]; simp
  simp only [mem_insert, mem_singleton] at hi hj
  have hne := b.hij
  unfold cut_triple_same_prediction at h
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · exact (h (Or.inl ⟨hi,hj⟩)).elim
  · exact Or.inl ⟨hi,hj⟩
  · exact (h (Or.inr ⟨hi,hj⟩)).elim
  · exact (hne (hi.trans hj.symm)).elim
  · exact Or.inr (Or.inr (Or.inl ⟨hi,hj⟩))
  · exact Or.inr (Or.inl ⟨hi,hj⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hi,hj⟩))
  · exact (hne (hi.trans hj.symm)).elim

theorem cut_triple_three_same_satellite {N : ℕ} (a b : CutTripleIndex N)
    (hc : cut_six_count (a,b) = 3) (hp : cut_triple_same_prediction a b) :
    b.k = a.k := by
  have he := cut_triple_labels_three a b hc
  have hk : b.k ∈ ({a.i,a.j,a.k} : Finset (Fin N)) := by rw [he]; simp
  simp only [mem_insert, mem_singleton] at hk
  obtain ⟨hi, hj⟩ := mem_predictionIndexSet.mp b.hk
  unfold cut_triple_same_prediction at hp
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa [← h₁, ← h₂, hi, hj] using hk
  · simpa [← h₁, ← h₂, hi, hj] using hk

end RieszChaos.ProofsB
