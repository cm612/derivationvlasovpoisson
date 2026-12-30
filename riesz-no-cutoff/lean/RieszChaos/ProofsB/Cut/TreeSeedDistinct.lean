module

public import RieszChaos.ProofsB.Cut.TreeSampleForest

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph Finset
open scoped Sym2

/-- Equal prediction edges cannot occur in separate components. -/
theorem cut_tree_pred_component {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N)
    {a b : ι} (he : cut_tree_pred_pair (A a) = cut_tree_pred_pair (A b)) :
    (cut_tree_block_graph (fun a => cut_tree_block_marks (A a))).connectedComponentMk a =
      (cut_tree_block_graph (fun a => cut_tree_block_marks (A a))).connectedComponentMk b := by
  classical
  by_cases hab : a = b
  · rw [hab]
  · have ha (t : ι) : (A t).i ∈ cut_tree_block_marks (A t) := by
      cases h : (A t).k <;> simp [cut_tree_block_marks,h]
    have hb (t : ι) : (A t).j ∈ cut_tree_block_marks (A t) := by
      cases h : (A t).k <;> simp [cut_tree_block_marks,h]
    apply SimpleGraph.ConnectedComponent.sound
    apply Adj.reachable
    refine ⟨hab,Finset.not_disjoint_iff.mpr ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨h₁,_⟩ | ⟨h₁,_⟩
    · exact ⟨_,ha a,h₁.symm ▸ ha b⟩
    · exact ⟨_,ha a,h₁.symm ▸ hb b⟩

theorem cut_tree_pred_edge_eq_iff {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) (a b : ι) :
    cut_tree_prediction_edge A a = cut_tree_prediction_edge A b ↔
      cut_tree_pred_pair (A a) = cut_tree_pred_pair (A b) := by
  have h : Function.Injective (Sym2.map (Subtype.val : cut_tree_active_marks A → Fin N)) :=
    Sym2.map.injective Subtype.val_injective
  exact h.eq_iff.symm

end RieszChaos.ProofsB
