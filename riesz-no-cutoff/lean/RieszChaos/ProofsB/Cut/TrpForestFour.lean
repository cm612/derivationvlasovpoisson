module

public import RieszChaos.ProofsB.Cut.TrpForestOrder
public import RieszChaos.ProofsB.Cut.TrpForestLabels

@[expose] public section

namespace RieszChaos.ProofsB

open Finset

set_option maxHeartbeats 500000 in
private theorem cut_triple_four_extension {N : ℕ} (a : CutTripleIndex N) (u v : Fin N) (huv : u ≠ v)
    (hc : (insert a.k ({a.i,a.j,u,v} : Finset (Fin N))).card = 4) :
    ∃ (T : CutForest (N := N) (Fin 3) 3),
      cut_triple_edge T 0 a.i a.j ∧ cut_triple_edge T 2 u v ∧
      cut_triple_edge T 1 a.i a.k := by
  let A : Finset (Fin N) := {a.i,a.j,a.k}
  have he : insert a.k ({a.i,a.j,u,v} : Finset (Fin N)) = insert u (insert v A) := by
    ext x; simp [A]; tauto
  rw [he] at hc
  obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp a.hk
  have hA : A.card = 3 := by simp [A,a.hij,hi.symm,hj.symm]
  have horders : (u ∉ A ∧ v ∈ A) ∨ (v ∉ A ∧ u ∈ A) := by
    by_cases hu : u ∈ A
    · right
      refine ⟨?_,hu⟩
      intro hv
      rw [insert_eq_of_mem hv, insert_eq_of_mem hu, hA] at hc
      omega
    · left
      refine ⟨hu,?_⟩
      by_contra hv
      have hnot : u ∉ insert v A := by simp [hu,huv]
      rw [card_insert_of_notMem hnot, card_insert_of_notMem hv, hA] at hc
      omega
  have haux (o p : Fin N) (ho : o ∉ A) (hp : p ∈ A) :
      ∃ T : CutForest (N := N) (Fin 3) 3,
        cut_triple_edge T 0 a.i a.j ∧ cut_triple_edge T 2 o p ∧
        cut_triple_edge T 1 a.i a.k := by
    let V : Fin 4 → Fin N := ![a.i,a.j,a.k,o]
    have ho' : o ≠ a.i ∧ o ≠ a.j ∧ o ≠ a.k := by simpa [A] using ho
    have hV : Function.Injective V := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [V, a.hij, a.hij.symm, hi, hi.symm, hj, hj.symm,
        ho'.1, ho'.1.symm, ho'.2.1, ho'.2.1.symm, ho'.2.2, ho'.2.2.symm] at hij ⊢
    have hex : ∃ q : Fin 3, V q.castSucc = p := by
      simp only [A,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    obtain ⟨q,hq⟩ := hex
    let P : Fin 3 → Fin 4 := ![0,0,q.castSucc]
    have hP (e : Fin 3) : (P e).val < e.val+1 := by
      fin_cases e
      · change (0 : ℕ) < 1; decide
      · change (0 : ℕ) < 2; decide
      · exact q.isLt
    let T := cut_triple_ordered_forest V hV P hP
    have h0 : cut_triple_edge T 0 a.j a.i := cut_triple_ordered_edge V hV P hP 0
    have h1 : cut_triple_edge T 1 a.k a.i := cut_triple_ordered_edge V hV P hP 1
    have h2 : cut_triple_edge T 2 o (V q.castSucc) := cut_triple_ordered_edge V hV P hP 2
    rw [hq] at h2
    exact ⟨T,(cut_triple_edge_comm T 0 _ _).mp h0,h2,(cut_triple_edge_comm T 1 _ _).mp h1⟩
  rcases horders with ⟨hu,hv⟩ | ⟨hv,hu⟩
  · exact haux u v hu hv
  · obtain ⟨T,h0,h2,h1⟩ := haux v u hv hu
    exact ⟨T,h0,(cut_triple_edge_comm T 2 _ _).mp h2,h1⟩

set_option maxHeartbeats 500000 in
/-- A four-label distinct term retains the switch from one of the triples. -/
theorem cut_triple_four_forest {N : ℕ} (a b : CutTripleIndex N)
    (hd : ¬cut_triple_same_prediction a b) (hc : cut_six_count (a,b) = 4) :
    (∃ (T : CutForest (N := N) (Fin 3) 3),
      cut_triple_edge T 0 a.i a.j ∧ cut_triple_edge T 2 b.i b.j ∧
      cut_triple_edge T 1 a.i a.k) ∨
    (∃ (T : CutForest (N := N) (Fin 3) 3),
      cut_triple_edge T 2 a.i a.j ∧ cut_triple_edge T 0 b.i b.j ∧
      cut_triple_edge T 1 b.i b.k) := by
  rcases cut_triple_four_retained_switch a b hd hc with ha | hb
  · exact Or.inl (cut_triple_four_extension a b.i b.j b.hij ha)
  · right
    have he : ({a.i,a.j,b.i,b.j} : Finset (Fin N)) = {b.i,b.j,a.i,a.j} := by
      ext x
      simp only [mem_insert,mem_singleton]
      constructor <;> rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    change (insert b.k ({a.i,a.j,b.i,b.j} : Finset (Fin N))).card = 4 at hb
    rw [he] at hb
    obtain ⟨T,h0,h2,h1⟩ := cut_triple_four_extension b a.i a.j a.hij hb
    exact ⟨T,h2,h0,h1⟩

end RieszChaos.ProofsB
