module

public import RieszChaos.Setting.ProfileDefs

/-! # Profile hypotheses for the predicted paths -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ContDiff

/-- The hypotheses on the density generating the Vlasov paths. The sampling
law and the symbol used for the signed estimate can vary independently. -/
structure SgcPath (α T : ℝ) (g : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  nonnegative : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z
  classical : IsClassicalVlasovOnInterval α T g
  schwartz : UniformSchwartz T g
  field_boundedLipschitz : UniformBoundedLipschitzField α T g
  initial_mass_one : (∫ z : Phase, g 0 z) = 1

/-- Positive base profiles satisfy the path hypotheses. -/
theorem sgl_path_of_base {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hg : BaseProfile α T g) : SgcPath α T g where
  hT := hg.hT
  nonnegative := fun t ht z => (hg.positive t ht z).le
  classical := hg.classical
  schwartz := hg.schwartz
  field_boundedLipschitz := hg.field_boundedLipschitz
  initial_mass_one := hg.initial_mass_one

#print axioms sgl_path_of_base

end RieszChaos.ProofsB
