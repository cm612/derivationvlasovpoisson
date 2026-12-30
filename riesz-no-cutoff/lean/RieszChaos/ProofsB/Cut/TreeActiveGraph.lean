module

public import RieszChaos.ProofsB.Cut.TreeBlockMarkGraph

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph

def cut_tree_active_marks {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) :
    Set (Fin N) := {i | ∃ a, i ∈ cut_tree_block_marks (A a)}

def cut_tree_active_graph {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) :
    SimpleGraph (cut_tree_active_marks A) :=
  (cut_tree_mark_graph A).induce (cut_tree_active_marks A)

/-- Restricting the graph to the sampled labels preserves their
connectivity. Inactive particle labels do not affect the depth budget. -/
theorem cut_tree_active_reach {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N)
    (i j : cut_tree_active_marks A) :
    (cut_tree_active_graph A).Reachable i j ↔ (cut_tree_mark_graph A).Reachable i.val j.val := by
  constructor
  · intro h
    let f : (cut_tree_active_graph A) →g cut_tree_mark_graph A :=
      ⟨Subtype.val,fun h => h⟩
    change (cut_tree_mark_graph A).Reachable (f i) (f j)
    exact h.map f
  · rintro ⟨p⟩
    have hw (x) (hx : x ∈ p.support) : x ∈ cut_tree_active_marks A := by
      by_cases he : i.val = x
      · rw [← he]; exact i.property
      have hr := p.reachable_of_mem_support p.start_mem_support hx
      obtain ⟨q⟩ := hr
      have hn : ¬ q.Nil := by intro h; exact he h.eq
      obtain ⟨e,he',hx'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp q.end_mem_support
      induction e using Sym2.ind with
      | _ y z =>
        obtain ⟨a,ha,hb⟩ := cut_tree_mark_graph_support A (q.adj_of_mem_edges he')
        rcases Sym2.mem_iff.mp hx' with rfl|rfl
        · exact ⟨a,ha⟩
        · exact ⟨a,hb⟩
    exact ⟨p.induce _ hw⟩

end RieszChaos.ProofsB
