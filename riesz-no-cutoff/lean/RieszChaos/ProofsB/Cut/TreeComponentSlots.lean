module

public import RieszChaos.ProofsB.Cut.TreeBlockGraph
public import RieszChaos.ProofsB.Cut.TreeComponentBudget

@[expose] public section
namespace RieszChaos.ProofsB

open Finset SimpleGraph

noncomputable def cut_tree_component_size {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) : ℕ := by
  classical
  exact (univ.filter (fun x => G.connectedComponentMk x = c)).card

/-- All component sizes sum to the actual number of block occurrences. -/
theorem cut_tree_component_size_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, cut_tree_component_size G c = Fintype.card V := by
  classical
  unfold cut_tree_component_size
  simpa [sum_const] using
    (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset V))
      (t := (univ : Finset G.ConnectedComponent)) (g := G.connectedComponentMk)
      (fun _ _ => mem_univ _) (fun _ => (1:ℕ)))

/-- Every incident component has two separate occurrences, even when
both sampled blocks have the same labels. -/
theorem cut_tree_component_size_ge_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ∀ t, ∃ v, t ≠ v ∧ G.Reachable t v)
    (c : G.ConnectedComponent) : 2 ≤ cut_tree_component_size G c := by
  classical
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ x =>
    obtain ⟨y,hxy,hy⟩ := hG x
    unfold cut_tree_component_size
    have hx' : x ∈ univ.filter (fun z => G.connectedComponentMk z = G.connectedComponentMk x) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hy' : y ∈ univ.filter (fun z => G.connectedComponentMk z = G.connectedComponentMk x) :=
      mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.sound hy.symm⟩
    have hcard : ({x,y} : Finset V).card = 2 := by simp [hxy]
    rw [← hcard]
    exact card_le_card (Finset.insert_subset_iff.mpr ⟨hx',Finset.singleton_subset_iff.mpr hy'⟩)

end RieszChaos.ProofsB
