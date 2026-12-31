module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1Meas

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1Meas`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma vlasovMeasure_singleton_eq_zero_gen {lawD : ℝ → Phase → ℝ} (s : ℝ) (z : Phase) :
    vlasovMeasure lawD s {z} = 0 := by
  unfold vlasovMeasure
  rw [withDensity_apply _ (measurableSet_singleton z)]
  have hvol : (volume : Measure Phase) {z} = 0 := by
    have hz : ({z} : Set Phase) = ({z.1} : Set Pos) ×ˢ ({z.2} : Set Pos) := by
      ext p
      simp only [Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    rw [hz]
    change ((volume : Measure Pos).prod (volume : Measure Pos))
      (({z.1} : Set Pos) ×ˢ ({z.2} : Set Pos)) = 0
    rw [Measure.prod_prod, volume_pos_singleton_eq_zero z.1, zero_mul]
  exact setLIntegral_measure_zero {z} _ hvol

end RieszChaos.ProofsB.S10.R1
