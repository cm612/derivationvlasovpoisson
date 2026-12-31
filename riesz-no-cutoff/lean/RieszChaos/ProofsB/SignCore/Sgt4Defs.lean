module

public import RieszChaos.ProofsB.SignCore.SgtDefs
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.Cut.PathIncrement

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The position attached to an edge: at the initial time, at an offset along the predicted
paths, or at an offset along the independent paths. -/
inductive SgtPlace
  | start
  | pred (t : ℝ)
  | indep (t : ℝ)

/-- The offset of an edge lies in the window. -/
def SgtPlace.ok (h : ℝ) : SgtPlace → Prop
  | .start => True
  | .pred t => t ∈ Icc 0 h
  | .indep t => t ∈ Icc 0 h

/-- The relative position attached to an edge. -/
noncomputable def sgtEdge (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N) (Z : Config N) :
    SgtPlace → Pos
  | .start => position (Z i) - position (Z j)
  | .pred t => cut_tree_position D n N s i j t Z
  | .indep t => position (independentPath D.flow.Φ s t (Z i)) -
      position (independentPath D.flow.Φ s t (Z j))

end RieszChaos.ProofsB
