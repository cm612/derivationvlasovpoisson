module
public import ChaosF.Section6.Proofs.CoarseGraphCut

@[expose] public section
namespace ChaosF.Proofs
open Finset ChaosF.S6 Classical

theorem coarseGraphComp_eq {N : ℕ} (G : SimpleGraph (Fin N)) {i j : Fin N} (h : G.Reachable i j) :
    coarseGraphComp G i = coarseGraphComp G j := by
  ext k
  simp only [coarseGraphComp_mem]
  exact ⟨h.symm.trans,h.trans⟩

/-- Keep only components of size at most m, disjoint from an auxiliary
omission set. Bound the loss using the number of oversized vertices,
rather than the number of initially omitted centres in such components. -/
theorem coarseGraph_list {N : ℕ} (G : SimpleGraph (Fin N)) (m : ℕ) (D : Finset (Fin N)) :
    ∃ S : Finset (Fin N), (∀ i ∈ S, ∀ j, G.Reachable i j → j ∈ S) ∧
      (∀ i ∈ S, (coarseGraphComp G i).card ≤ m) ∧ Disjoint S D ∧
      Sᶜ.card ≤ (univ.filter fun i => m < (coarseGraphComp G i).card).card + m*D.card := by
  classical
  let B := univ.filter fun i => m < (coarseGraphComp G i).card
  let O := (D \ B).biUnion fun i => coarseGraphComp G i
  let S := (B ∪ O)ᶜ
  have hO : O.card ≤ m*D.card := by
    calc
      _ ≤ ∑ i ∈ D \ B, (coarseGraphComp G i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ D \ B, m := sum_le_sum fun i hi => by
        have hh := (mem_sdiff.mp hi).2
        simpa only [B,mem_filter,mem_univ,true_and,not_lt] using hh
      _ = (D \ B).card*m := by simp
      _ ≤ _ := by rw [mul_comm m]; exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  refine ⟨S,?_,?_,?_,?_⟩
  · intro i hi j hij
    have hi' := mem_compl.mp hi
    apply mem_compl.mpr
    intro hj
    rcases mem_union.mp hj with hj|hj
    · have hj' := (mem_filter.mp hj).2
      rw [←coarseGraphComp_eq G hij] at hj'
      exact hi' (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hj'⟩))
    · obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp hj
      have hki := (coarseGraphComp_mem G k j).mp hkj |>.trans hij.symm
      exact hi' (mem_union_right _ (mem_biUnion.mpr ⟨k,hk,(coarseGraphComp_mem G k i).mpr hki⟩))
  · intro i hi
    have hi' : i ∉ B := fun hb => (mem_compl.mp hi) (mem_union_left _ hb)
    simpa only [B,mem_filter,mem_univ,true_and,not_lt] using hi'
  · refine disjoint_left.mpr fun i hi hiD => ?_
    have hi' := mem_compl.mp hi
    by_cases hib : i ∈ B
    · exact hi' (mem_union_left _ hib)
    · exact hi' (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hiD,hib⟩,(coarseGraphComp_mem G i i).mpr SimpleGraph.Reachable.rfl⟩))
  · change ((B ∪ O)ᶜ)ᶜ.card ≤ _
    rw [compl_compl]
    exact (card_union_le _ _).trans (Nat.add_le_add_left hO _)

/-- A list closed for an enlarged graph, bounded components and slow
marks, is contained in the original canonical list. -/
theorem coarseGraph_list_canon {F : Pred} {N : ℕ} (s A : ℝ) (Z : Config N) (G : SimpleGraph (Fin N))
    (hG : F.cgraph s Z A ≤ G) (m : ℕ) (S : Finset (Fin N))
    (hS : ∀ i ∈ S, ∀ j, G.Reachable i j → j ∈ S)
    (hm : ∀ i ∈ S, (coarseGraphComp G i).card ≤ m)
    (hv : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2) :
    S ⊆ F.canon s Z A m ∧
      (∀ i ∈ S, ∀ j, (F.cgraph s Z A).Adj i j → j ∈ S) ∧
      (∀ i ∈ S, (F.ccomp s Z A i).card ≤ m) := by
  classical
  have hsub (i : Fin N) : F.ccomp s Z A i ⊆ coarseGraphComp G i := by
    intro j hj
    exact (coarseGraphComp_mem G i j).mpr (((coarse_comp_mem s Z A i j).mp hj).mono hG)
  refine ⟨?_,fun i hi j hj => hS i hi j ((hG hj).reachable),fun i hi => (card_le_card (hsub i)).trans (hm i hi)⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,(card_le_card (hsub i)).trans (hm i hi),?_⟩
  intro j hj
  exact hv j (hS i hi j ((coarseGraphComp_mem G i j).mp (hsub i hj)))
end ChaosF.Proofs
