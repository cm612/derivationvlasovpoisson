module

public import RieszChaos.ProofsB.Cut.TreeSampleForest
public import RieszChaos.ProofsB.Cut.TreeOccurrencePartition

@[expose] public section
namespace RieszChaos.ProofsB

open Finset Set

/-- The selected chart factors, with the occurrence carried by each
prediction or visit and both occurrences carried by a repeated seed. -/
structure CutTreeAllocation {N m : ℕ} {O P S W E : Type}
    (B : O → CutTreeBlock N) (T : CutForest (N := N) (P ⊕ (S ⊕ W)) m) where
  occurrence : (P ⊕ ((S × Bool) ⊕ E)) ≃ O
  visit : W ↪ O
  full_edge : ∀ a : P, cut_tree_chart_edges T (.inl a) =
    cut_tree_pred_pair (B (occurrence (.inl a)))
  repeated_edge : ∀ a : S, ∀ b : Bool, cut_tree_chart_edges T (.inr (.inl a)) =
    cut_tree_pred_pair (B (occurrence (.inr (.inl (a,b)))))
  visit_edge : ∀ a : W, ∃ k, (B (visit a)).k = some k ∧
    cut_tree_chart_edges T (.inr (.inr a)) = cut_tree_visit_pair (B (visit a)) k

/-- A disjoint collection of selected ordinary and repeated prediction
occurrences, and of selected visit occurrences, determines the allocation.
The unselected predictions become its discard type. -/
theorem cut_tree_allocate {N m : ℕ} {O P S W : Type} [Fintype O]
    (B : O → CutTreeBlock N) (T : CutForest (N := N) (P ⊕ (S ⊕ W)) m)
    (full : P ↪ O) (rep : S × Bool ↪ O) (visit : W ↪ O)
    (hdis : Disjoint (Set.range full) (Set.range rep))
    (hfull : ∀ a : P, cut_tree_chart_edges T (.inl a) = cut_tree_pred_pair (B (full a)))
    (hrep : ∀ a : S, ∀ b : Bool, cut_tree_chart_edges T (.inr (.inl a)) =
      cut_tree_pred_pair (B (rep (a,b))))
    (hvisit : ∀ a : W, ∃ k, (B (visit a)).k = some k ∧
      cut_tree_chart_edges T (.inr (.inr a)) = cut_tree_visit_pair (B (visit a)) k) :
    ∃ E : Type, ∃ _ : Fintype E, Nonempty (CutTreeAllocation (E := E) B T) := by
  obtain ⟨E,_,e,he,he'⟩ := cut_tree_occurrence_partition full rep hdis
  refine ⟨E,inferInstance,⟨⟨e,visit,?_,?_,hvisit⟩⟩⟩
  · intro a
    rw [he]
    exact hfull a
  · intro a b
    rw [he']
    exact hrep a b

end RieszChaos.ProofsB
