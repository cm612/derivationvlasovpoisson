module

public import RieszChaos.ProofsB.Cut.TreeSeedSelect

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph
open scoped Sym2

/-- The union of the acyclic seeds of separate components is acyclic.
The component name of each endpoint is retained through a walk. -/
theorem cut_tree_seed_union {V C : Type*} (color : V → C) (H : C → SimpleGraph V)
    (ha : ∀ c, (H c).IsAcyclic)
    (hc : ∀ c x y, (H c).Adj x y → color x = c ∧ color y = c) :
    (⨆ c, H c).IsAcyclic := by
  let T := ⨆ c, H c
  have hstep {x y : V} (h : T.Adj x y) : color x = color y := by
    obtain ⟨c,hxy⟩ := iSup_adj.mp h
    exact (hc c x y hxy).1.trans (hc c x y hxy).2.symm
  have hr {x y : V} (h : T.Reachable x y) : color x = color y := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hstep h).trans ih
  change T.IsAcyclic
  intro x p hp
  have hmem (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (H (color x)).edgeSet := by
    induction e using Sym2.ind with
    | _ y z =>
      have hxy := p.reachable_of_mem_support p.start_mem_support (p.fst_mem_support_of_mem_edges he)
      obtain ⟨c,hc'⟩ := iSup_adj.mp (p.adj_of_mem_edges he)
      have hxy' : color x = c := (hr hxy).trans (hc c y z hc').1
      change (H (color x)).Adj y z
      rw [hxy']
      exact hc'
  exact ha (color x) (p.transfer _ hmem) (hp.transfer hmem)

end RieszChaos.ProofsB
