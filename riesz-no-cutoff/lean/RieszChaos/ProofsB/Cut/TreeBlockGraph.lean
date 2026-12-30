module

public import RieszChaos.ProofsB.Cut.TreeSelect
public import RieszChaos.ProofsB.Cut.TreeIncidentPositive

@[expose] public section
namespace RieszChaos.ProofsB

open SimpleGraph

/-- Vertices are block occurrences. Even identical blocks have different
vertices when they occur in different places of the incident expansion. -/
def cut_tree_block_graph {N : ℕ} {ι : Type*} (B : ι → Finset (Fin N)) :
    SimpleGraph ι where
  Adj a b := a ≠ b ∧ ¬ Disjoint (B a) (B b)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The 32 incident choices give 64 separate occurrences. The two
occurrences of any slot lie in the same component. -/
theorem cut_tree_occurrence_component {N r : ℕ} {ι : Type*}
    (B : ι → Finset (Fin N)) (a : Fin r → (Fin N × ι × ι))
    (ha : ∀ t, (a t).1 ∈ B (a t).2.1 ∧ (a t).1 ∈ B (a t).2.2) :
    let b := fun t : Fin r × Bool => B (if t.2 then (a t.1).2.1 else (a t.1).2.2)
    let G := cut_tree_block_graph b
    ∀ t : Fin r × Bool, ∃ v : Fin r × Bool, t ≠ v ∧ G.Reachable t v := by
  intro b G t
  let v := (t.1,!t.2)
  have hn : t ≠ v := by
    intro h
    have he := congrArg Prod.snd h
    cases h' : t.2 <;> simp [v,h'] at he
  refine ⟨v,hn,Adj.reachable ?_⟩
  change t ≠ v ∧ ¬ Disjoint (b t) (b v)
  refine ⟨hn,fun h => ?_⟩
  have ht : (a t.1).1 ∈ b t := by cases h' : t.2 <;> simp [b,h',(ha _).1,(ha _).2]
  have hv : (a t.1).1 ∈ b v := by cases h' : t.2 <;> simp [b,v,h',(ha _).1,(ha _).2]
  exact Finset.disjoint_left.mp h ht hv

end RieszChaos.ProofsB
