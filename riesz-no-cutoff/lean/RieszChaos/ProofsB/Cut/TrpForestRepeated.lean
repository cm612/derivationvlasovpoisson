module

public import RieszChaos.ProofsB.Cut.TrpForestOrder
public import RieszChaos.ProofsB.Cut.ForestVisit

@[expose] public section

namespace RieszChaos.ProofsB

open Finset

theorem cut_triple_three_visit_labels {N : ℕ} (a : CutTripleIndex N) :
    ∃ V : CutVisitLabels (Fin 1) a.i a.j,
      V.leaf 0 = a.k ∧ V.near 0 = true := by
  obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp a.hk
  exact ⟨⟨a.hij,fun _ => a.k,fun _ _ _ => Subsingleton.elim _ _,fun _ => hi,
    fun _ => hj,fun _ => true⟩,rfl,rfl⟩

theorem cut_triple_repeated_satellites_ne {N : ℕ} (a b : CutTripleIndex N)
    (hc : cut_six_count (a,b) = 4) (hp : cut_triple_same_prediction a b) : a.k ≠ b.k := by
  intro he
  have hb : ({b.i,b.j,b.k} : Finset (Fin N)) = {a.i,a.j,a.k} := by
    rcases hp with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [hi,hj,← he]
    · rw [hi,hj,← he,insert_comm]
  obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp a.hk
  unfold cut_six_count at hc
  rw [cut_triple_labels_union, hb, union_self] at hc
  simp [hi.symm,hj.symm,a.hij] at hc

theorem cut_triple_four_visit_labels {N : ℕ} (a b : CutTripleIndex N)
    (hc : cut_six_count (a,b) = 4) (hp : cut_triple_same_prediction a b) :
    ∃ V : CutVisitLabels (Fin 2) a.i a.j,
      V.leaf 0 = a.k ∧ V.leaf 1 = b.k ∧
      (if V.near 0 then a.i else a.j) = a.i ∧
      (if V.near 1 then a.i else a.j) = b.i := by
  obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp a.hk
  obtain ⟨hi',hj'⟩ := mem_predictionIndexSet.mp b.hk
  have hk := cut_triple_repeated_satellites_ne a b hc hp
  have hnoti : b.k ≠ a.i := by
    rcases hp with ⟨hi₁,_⟩ | ⟨_,hj₁⟩
    · rwa [hi₁] at hi'
    · rwa [hj₁] at hj'
  have hnotj : b.k ≠ a.j := by
    rcases hp with ⟨_,hj₁⟩ | ⟨hi₁,_⟩
    · rwa [hj₁] at hj'
    · rwa [hi₁] at hi'
  let leaf : Fin 2 → Fin N := ![a.k,b.k]
  let near : Fin 2 → Bool := ![true,decide (b.i = a.i)]
  have hinj : Function.Injective leaf := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [leaf,hk,hk.symm] at h ⊢
  have hli (e : Fin 2) : leaf e ≠ a.i := by
    fin_cases e
    · exact hi
    · exact hnoti
  have hlj (e : Fin 2) : leaf e ≠ a.j := by
    fin_cases e
    · exact hj
    · exact hnotj
  refine ⟨⟨a.hij,leaf,hinj,hli,hlj,near⟩,rfl,rfl,rfl,?_⟩
  rcases hp with ⟨he,_⟩ | ⟨he,_⟩ <;> simp [near,he,a.hij.symm]

end RieszChaos.ProofsB
