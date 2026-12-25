module

public import RieszChaos.ProofsB.Dense.ActualMarginalAffinity

/-! # Joint measurability of the exact Newton representative -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- A Newton flow modified to be constant on the collision set is
jointly Borel. No assumption on the arbitrary original values there
is used. -/
theorem dense_collision_free_flow_joint {α : ℝ} {N : ℕ} {S : ℝ→Config N→Config N}
    (hS : IsRieszParticleFlow α S) :
    Measurable (Function.uncurry (collisionFreeFlowModification S)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro z
    by_cases hz : z∈collisionSet N
    · simpa only [collisionFreeFlowModification_of_mem S _ hz] using
        (continuous_const : Continuous (fun _ : ℝ=>z))
    · have hz' : IsCollisionFree z := by rwa [isCollisionFree_iff_not_mem_collisionSet]
      have hh : Continuous (fun t=>S t z) := continuous_iff_continuousAt.mpr
        (fun t=>(hS.deriv t z hz').continuousAt)
      simpa only [collisionFreeFlowModification_agree S _ hz] using hh
  · exact fun t=>measurable_collisionFreeFlowModification S t (hS.measurable t)

end RieszChaos.ProofsB
