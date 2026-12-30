module

public import RieszChaos.ProofsB.RadialMoment

/-! # Singular weights for the time integrals -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- The time-separation factor, with the diagonal allowed to have infinite weight. -/
noncomputable def varSupWeight (a s t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal |s - t|) ^ (-a)

theorem varSupWeight_meas (a : ℝ) : Measurable (Function.uncurry (varSupWeight a)) := by
  unfold Function.uncurry varSupWeight
  fun_prop

end RieszChaos.ProofsB
