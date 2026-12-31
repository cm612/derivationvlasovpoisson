module

public import RieszChaos.ProofsB.Cut.TreeSelectChart
public import RieszChaos.ProofsB.Cut.TreeEdgeChoose

@[expose] public section
namespace RieszChaos.ProofsB

open scoped Sym2

/-- The child coordinates of a chart correspond to distinct undirected
edges. Opposite orientations would contradict the depth inequalities. -/
def cut_tree_chart_edges {N m : ℕ} {ι : Type} (T : CutForest (N := N) ι m) :
    ι ↪ Sym2 (Fin N) where
  toFun a := s(T.child a,T.parent (T.child a))
  inj' := by
    intro a b he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨h₁,h₂⟩
    · exact T.injective h
    · exfalso
      have ha := T.lower _ (T.active a)
      have hb := T.lower _ (T.active b)
      rw [h₂,h₁] at ha
      exact (lt_asymm ha) hb

end RieszChaos.ProofsB
