module

public import RieszChaos.ProofsB.M3.MarkNested
public import RieszChaos.ProofsB.Mid.MidE2MarkedEval
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Mid.MidRieszVector

@[expose] public section

namespace RieszChaos.ProofsB
set_option synthInstance.maxSize 256
set_option maxSynthPendingDepth 8

open scoped ContDiff

/-- The unshifted primitive velocity covector is the first-mark gradient. -/
theorem mthree_primitiveG_eq_marked (p : Phase → Phase → ℝ) :
    midPrimitiveG p = midMarkedGradient p false := rfl

/-- The regularity and three jet bounds for the physical marked covectors. -/
theorem mthree_marked_covector_jets
    {p : Phase → Phase → ℝ} {x : Pos} {j : Phase}
    (hp : ContDiff ℝ 3 (fun a : Pos × Pos => p (x,a.1) (j.1,a.2)))
    (sourceJ : Bool) :
    let q := fun a : Pos × Pos => p (x,a.1) (j.1,a.2)
    let g := fun v => midMarkedGradient p sourceJ (x,v) j
    ContDiff ℝ 2 g ∧ ∀ v,
      ‖g v‖ ≤ ‖iteratedFDeriv ℝ 1 q (v,j.2)‖ ∧
      ‖fderiv ℝ g v‖ ≤ ‖iteratedFDeriv ℝ 2 q (v,j.2)‖ ∧
      ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ ‖iteratedFDeriv ℝ 3 q (v,j.2)‖ := by
  exact mthree_marked_velocity_mapped_jets (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ))
    ContinuousLinearMap.norm_id_le hp sourceJ j.2

/-- Riesz representation preserves all three jet bounds for the physical
marked vector gradients, for either choice of observation mark. -/
theorem mthree_marked_vector_jets
    {p : Phase → Phase → ℝ} {x : Pos} {j : Phase}
    (hp : ContDiff ℝ 3 (fun a : Pos × Pos => p (x,a.1) (j.1,a.2)))
    (sourceJ : Bool) :
    let q := fun a : Pos × Pos => p (x,a.1) (j.1,a.2)
    let g := fun v => midRieszCLM (midMarkedGradient p sourceJ (x,v) j)
    ContDiff ℝ 2 g ∧ ∀ v,
      ‖g v‖ ≤ ‖iteratedFDeriv ℝ 1 q (v,j.2)‖ ∧
      ‖fderiv ℝ g v‖ ≤ ‖iteratedFDeriv ℝ 2 q (v,j.2)‖ ∧
      ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ ‖iteratedFDeriv ℝ 3 q (v,j.2)‖ := by
  have hR : ‖midRieszCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro D
    rw [mid_riesz_norm, one_mul]
  exact mthree_marked_velocity_mapped_jets midRieszCLM hR hp sourceJ j.2

end RieszChaos.ProofsB
