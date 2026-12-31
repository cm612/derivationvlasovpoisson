module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Zero.FiberZeroAux

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Zero.FiberZeroAux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

lemma m7zz_oneParticleMeasure_position_eq_zero_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (x0 : Pos) :
    oneParticleMeasure (lawD s) {z : Phase | position z = x0} = 0 := by
  classical
  have hAmeas : MeasurableSet {z : Phase | position z = x0} := by
    have h : {z : Phase | position z = x0} = position ⁻¹' ({x0} : Set Pos) := rfl
    rw [h]
    exact (measurableSet_singleton x0).preimage continuous_fst.measurable
  have hvol : (volume : Measure Phase) {z : Phase | position z = x0} = 0 := by
    have hEq : {z : Phase | position z = x0} =
        ({x0} : Set Pos) ×ˢ (Set.univ : Set Pos) := by
      ext z
      simp [position]
    rw [hEq, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton]
    simp
  unfold oneParticleMeasure
  rw [withDensity_apply _ hAmeas]
  exact setLIntegral_measure_zero _ _ hvol

