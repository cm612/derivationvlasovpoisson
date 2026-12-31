module

public import RieszChaos.ProofsB.Cut.TreeBlockReach

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph

/-- Choose two distinct prediction edges if the component has them.
Otherwise any two distinct occurrences furnish its repeated seed. -/
theorem cut_tree_component_seed {V E : Type*} (G : SimpleGraph V)
    (pred : V → E) (hG : ∀ a, ∃ b, a ≠ b ∧ G.Reachable a b)
    (c : G.ConnectedComponent) :
    ∃ a b, G.connectedComponentMk a = c ∧ G.connectedComponentMk b = c ∧ a ≠ b ∧
      (pred a ≠ pred b ∨ ∀ x, G.connectedComponentMk x = c → pred x = pred a) := by
  classical
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ a =>
    by_cases h : ∃ b, G.connectedComponentMk b = G.connectedComponentMk a ∧ pred a ≠ pred b
    · obtain ⟨b,hb,he⟩ := h
      exact ⟨a,b,rfl,hb,fun h => he (congrArg pred h),Or.inl he⟩
    · obtain ⟨b,hne,hab⟩ := hG a
      refine ⟨a,b,rfl,SimpleGraph.ConnectedComponent.sound hab.symm,hne,Or.inr ?_⟩
      intro x hx
      by_contra hn
      exact h ⟨x,hx,fun he => hn he.symm⟩

/-- Different occurrence components never share a mark. -/
theorem cut_tree_component_marks_disjoint {ι : Type*} {N : ℕ} (B : ι → Finset (Fin N))
    {a b : ι} (h : (cut_tree_block_graph B).connectedComponentMk a ≠
      (cut_tree_block_graph B).connectedComponentMk b) : Disjoint (B a) (B b) := by
  by_contra h'
  have hab : a ≠ b := fun he => h (congrArg (cut_tree_block_graph B).connectedComponentMk he)
  exact h (SimpleGraph.ConnectedComponent.sound
    (show (cut_tree_block_graph B).Adj a b from ⟨hab,h'⟩).reachable)

end RieszChaos.ProofsB
