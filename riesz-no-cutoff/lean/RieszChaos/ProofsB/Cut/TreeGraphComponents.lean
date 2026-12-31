module

public import RieszChaos.ProofsB.Cut.TreeActualSelection

@[expose] public section
namespace RieszChaos.ProofsB

open SimpleGraph

/-- Taking a sampled endpoint identifies the occurrence components with
the active-label components. -/
noncomputable def cut_tree_graph_components {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) :
    (cut_tree_block_graph (fun a => cut_tree_block_marks (A a))).ConnectedComponent ≃
      (cut_tree_active_graph A).ConnectedComponent := by
  classical
  let K := cut_tree_block_graph (fun a => cut_tree_block_marks (A a))
  let G := cut_tree_active_graph A
  let x := fun a => cut_tree_pred_end A a false
  have hx (a : ι) : (x a).val ∈ cut_tree_block_marks (A a) := by
    dsimp [x,cut_tree_pred_end]
    cases h : (A a).k <;> simp [cut_tree_block_marks,h]
  have he (a b : ι) : K.Reachable a b ↔ G.Reachable (x a) (x b) :=
    (cut_tree_mark_component_iff A (hx a) (hx b)).trans (cut_tree_active_reach A _ _).symm
  let f : K.ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun a => G.connectedComponentMk (x a))
      (fun a b p _ => SimpleGraph.ConnectedComponent.sound ((he a b).1 p.reachable))
  have hf (a : ι) : f (K.connectedComponentMk a) = G.connectedComponentMk (x a) := rfl
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using SimpleGraph.ConnectedComponent.ind with
    | _ a =>
      induction b using SimpleGraph.ConnectedComponent.ind with
      | _ b =>
        intro h
        rw [hf,hf] at h
        exact SimpleGraph.ConnectedComponent.sound ((he a b).2 (SimpleGraph.ConnectedComponent.exact h))
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ i =>
      obtain ⟨a,ha⟩ := i.property
      refine ⟨K.connectedComponentMk a,?_⟩
      rw [hf]
      exact SimpleGraph.ConnectedComponent.sound ((cut_tree_active_reach A (x a) i).2
        ((cut_tree_mark_connected A a _ (hx a)).symm.trans (cut_tree_mark_connected A a _ ha)))

end RieszChaos.ProofsB
