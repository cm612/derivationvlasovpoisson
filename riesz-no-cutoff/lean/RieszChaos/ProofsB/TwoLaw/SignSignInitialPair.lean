module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.Sign.SignInitialPair
public import RieszChaos.ProofsB.TwoLaw.ProofsVlasovFrame

/-! Version for two laws of
`RieszChaos.ProofsB.Sign.SignInitialPair`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

/-- The one-particle measure of the sampling law `lawN N` at a time of the profile interval is a
probability measure: this is the normalisation `lawN_prob` of the sampling laws. -/
lemma isProbabilityMeasure_oneParticleMeasure_of_strongProfile_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {N : ℕ} {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    IsProbabilityMeasure (oneParticleMeasure (lawN N s)) :=
  hf.lawN_prob N s hs

end RieszChaos
