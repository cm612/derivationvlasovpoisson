module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6Smooth4
public import RieszChaos.ProofsB.SignCore.SglPath

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB.S11Migrate.M7.M6Smooth

/-- Every `SgcPath` supplies the nonnegative classical Schwartz data needed for
Riesz-field `C¹` regularity.  Positivity of the density is not used. -/
def of_sgcPath {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f) :
    SgcSmooth α T f where
  hT := hf.hT
  classical := hf.classical
  schwartz := hf.schwartz

end RieszChaos.ProofsB.S11Migrate.M7.M6Smooth
