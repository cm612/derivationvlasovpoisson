module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.Weighted.Bounds01

/-! Version for two laws of
`RieszChaos.ProofsB.S11.Weighted.Bounds01`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma isFiniteMeasure_oneParticleMeasure_of_strong_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPack α T f lawN lawD) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    IsFiniteMeasure (oneParticleMeasure (lawD s)) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hint : Integrable (lawD s) (volume : Measure Phase) :=
    hf.lawD_integrable hsprof
  have hnn : 0 ≤ᵐ[(volume : Measure Phase)] lawD s :=
    Filter.Eventually.of_forall fun z => (hf.lawD_nonneg hsprof z)
  rw [isFiniteMeasure_iff]
  rw [oneParticleMeasure_apply MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_lt_top

end RieszChaos.ProofsB.S11
