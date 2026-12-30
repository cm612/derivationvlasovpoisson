module

public import RieszChaos.ProofsB.Cut.TreeSelect

@[expose] public section
namespace RieszChaos.ProofsB

open SimpleGraph

/-- In a one-edge graph a nontrivial reachable pair is precisely the
retained edge. -/
theorem cut_tree_one_edge_reach {V : Type*} (i j x y : V)
    (h : (SimpleGraph.edge i j).Reachable x y) :
    x = y ∨ (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl rfl
  | cons ha _ ih =>
    have he := (edge_adj _ _ _ _).1 ha
    rcases he.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases ih with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr (Or.inl ⟨rfl,h.symm⟩)
      · exact False.elim (he.2 h₁.symm)
      · exact Or.inl h₂.symm
    · rcases ih with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr (Or.inr ⟨rfl,h.symm⟩)
      · exact Or.inl h₂.symm
      · exact False.elim (he.2 h₁.symm)

/-- Two distinct prediction edges are a valid acyclic seed, including
when they share one endpoint. -/
theorem cut_tree_two_edge_seed {V : Type*} {i j x y : V} (hij : i ≠ j) (hxy : x ≠ y)
    (hne : ¬ ((x = i ∧ y = j) ∨ (x = j ∧ y = i))) :
    (SimpleGraph.edge i j ⊔ SimpleGraph.edge x y).IsAcyclic := by
  have h0 : ¬ (⊥ : SimpleGraph V).Reachable i j := by
    rintro ⟨p⟩
    cases p with
    | nil => exact hij rfl
    | cons h _ => exact h
  have h1 : (SimpleGraph.edge i j).IsAcyclic := by
    simpa using (isAcyclic_bot (V := V)).sup_edge_of_not_reachable h0
  exact h1.sup_edge_of_not_reachable (fun h => (cut_tree_one_edge_reach i j x y h).elim hxy hne)

end RieszChaos.ProofsB
