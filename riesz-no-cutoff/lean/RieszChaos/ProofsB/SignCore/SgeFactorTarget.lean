module

public import RieszChaos.ProofsB.SignCore.SgeFactorAssembly
public import RieszChaos.ProofsB.SignCore.SgeSymbolBounds

@[expose] public section

open Set Filter
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The symbol input in the sign argument follows from the path majorant and
the good-neighbourhood input. -/
theorem sge_factor_of_path (D : CutTrial) (hp : SgePathTarget D) (hb : sgm_nbhd D) :
    sgm_factor D := by
  exact sge_factor_of_bounds D hp hb (fun J _ hκ => sge_symbol_bounds D J hκ)

#print axioms sge_factor_of_path

end RieszChaos.ProofsB
