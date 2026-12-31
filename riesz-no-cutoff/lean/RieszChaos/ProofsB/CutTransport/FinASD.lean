module

public import RieszChaos.ProofsB.CutTransport.GfinS5
public import RieszChaos.ProofsB.CutTransport.GfinM4
public import RieszChaos.ProofsB.CutBIII.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.FinA

open RieszChaos
open RieszChaos.ProofsB

/-- Symbol data `SD(a)` of a family `a` for the trial `D`: the growth structure of
`CutSymbolGrowth D.T a`, and joint continuity of `(t, z) ↦ a N (flowClamp t) z` on
`ℝ × Phase` for every `N ≥ 1` (the predicted paths are evaluated at `flowClamp`ed times). -/
structure FiaSD (D : CutTrial) (a : ℕ → ℝ → Phase → Pos) : Prop where
  growth : Nonempty (RieszChaos.ProofsB.CutBIII.CutSymbolGrowth D.T a)
  cont : ∀ N : ℕ, 1 ≤ N →
    Continuous (Function.uncurry fun t : ℝ => a N (flowClamp D.T t))

end RieszChaos.ProofsB.FinA
