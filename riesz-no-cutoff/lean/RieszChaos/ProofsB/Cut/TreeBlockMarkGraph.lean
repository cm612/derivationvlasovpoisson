module

public import RieszChaos.ProofsB.Cut.TreeBlockData
public import RieszChaos.ProofsB.Cut.TreeBlockReach

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph Finset

/-- All prediction and visit edges of the sampled blocks. -/
def cut_tree_mark_graph {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun x y => ∃ a, (A a).i = x ∧
    ((A a).j = y ∨ (A a).k = some y)

theorem cut_tree_mark_pred {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) (a : ι) :
    (cut_tree_mark_graph A).Adj (A a).i (A a).j :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨(A a).pred_ne,Or.inl ⟨a,rfl,Or.inl rfl⟩⟩

theorem cut_tree_mark_visit {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) (a : ι)
    (k : Fin N) (hk : (A a).k = some k) :
    (cut_tree_mark_graph A).Adj (A a).i k :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨((A a).visit_ne k hk).1.symm,
    Or.inl ⟨a,rfl,Or.inr hk⟩⟩

theorem cut_tree_mark_connected {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N)
    (a : ι) (x : Fin N) (hx : x ∈ cut_tree_block_marks (A a)) :
    (cut_tree_mark_graph A).Reachable (A a).i x := by
  classical
  have h : x = (A a).i ∨ x = (A a).j ∨ (A a).k = some x := by
    cases hk : (A a).k <;> simp [cut_tree_block_marks,hk] at hx ⊢ <;> tauto
  rcases h with rfl|rfl|hk
  · rfl
  · exact (cut_tree_mark_pred A a).reachable
  · exact (cut_tree_mark_visit A a _ hk).reachable

theorem cut_tree_mark_graph_support {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N)
    {x y : Fin N} (h : (cut_tree_mark_graph A).Adj x y) :
    ∃ a, x ∈ cut_tree_block_marks (A a) ∧ y ∈ cut_tree_block_marks (A a) := by
  classical
  have hmem (x y : Fin N) (a : ι) (hx : (A a).i = x)
      (hy : (A a).j = y ∨ (A a).k = some y) :
      x ∈ cut_tree_block_marks (A a) ∧ y ∈ cut_tree_block_marks (A a) := by
    cases hk : (A a).k <;> simp [hk,cut_tree_block_marks] at hy ⊢ <;> aesop
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨a,hx,hy⟩ | ⟨a,hy,hx⟩
  · exact ⟨a,hmem x y a hx hy⟩
  · exact ⟨a,(hmem y x a hy hx).symm⟩

theorem cut_tree_mark_component_iff {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N)
    {a b : ι} {i j : Fin N} (hi : i ∈ cut_tree_block_marks (A a))
    (hj : j ∈ cut_tree_block_marks (A b)) :
    (cut_tree_block_graph (fun a => cut_tree_block_marks (A a))).Reachable a b ↔
      (cut_tree_mark_graph A).Reachable i j :=
  cut_tree_block_reach _ _ (fun a i j hi hj =>
    (cut_tree_mark_connected A a i hi).symm.trans (cut_tree_mark_connected A a j hj))
    (fun _ _ => cut_tree_mark_graph_support A) hi hj

end RieszChaos.ProofsB
