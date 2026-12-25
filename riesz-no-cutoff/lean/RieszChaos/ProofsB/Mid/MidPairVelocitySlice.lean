module

public import RieszChaos.ProofsB.Mid.MidPrimitiveDirection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Abstract pair-to-velocity derivative adapter, keeping the large
physical primitive opaque to elaboration. -/
theorem mid_pair_velocity_slice (p : Phase→Phase→ℝ)
    (hp : Differentiable ℝ (Function.uncurry p)) :
    ∀ i j : Phase, HasFDerivAt (fun v : Pos=>p (i.1,v) j)
      ((fderiv ℝ (Function.uncurry p) (i,j)).comp ((ContinuousLinearMap.inr ℝ Pos Pos).prod (0:Pos→L[ℝ] Phase))) i.2 := by
  letI : ContinuousSMul ℝ Phase := Prod.continuousSMul
  letI : ContinuousSMul ℝ (Phase×Phase) := Prod.continuousSMul
  intro i j
  let E : Pos→L[ℝ] (Phase×Phase) := (ContinuousLinearMap.inr ℝ Pos Pos).prod 0
  have hE : HasFDerivAt (fun v : Pos=>(((i.1,v):Phase),j)) E i.2 :=
    (hasFDerivAt_prodMk_right i.1 i.2).prodMk (hasFDerivAt_const j i.2)
  change HasFDerivAt ((Function.uncurry p) ∘ (fun v : Pos=>(((i.1,v):Phase),j))) ((fderiv ℝ (Function.uncurry p) (i,j)).comp E) i.2
  exact (hp (i,j)).hasFDerivAt.comp i.2 hE

end RieszChaos.ProofsB
