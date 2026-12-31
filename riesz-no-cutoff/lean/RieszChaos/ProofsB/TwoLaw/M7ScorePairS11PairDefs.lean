module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11PairDefs

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11PairDefs`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m7sc_bareWeight_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    (hprob : IsProbabilityMeasure (productLaw (lawN N) s N))
    {ci : Config N → Fin N → ℝ} (bound : ℝ) (j p : Fin N)
    (hci : ∀ Z q, 0 ≤ ci Z q) (hcimeas : ∀ q, Measurable (fun Z : Config N => ci Z q))
    (hbound : 0 ≤ bound) :
    Integrable (fun Z : Config N => bareWeight ci bound j p Z) (productLaw (lawN N) s N) := by
  haveI := hprob
  have hmeas := m7sc_bareWeight_measurable ci bound j p hcimeas
  refine Integrable.of_bound hmeas.aestronglyMeasurable bound ?_
  filter_upwards with Z
  have hmem := m7sc_bareWeight_mem_Icc ci bound j p Z (hci Z) hbound
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

end RieszChaos.ProofsB.S11
