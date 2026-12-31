module

public import RieszChaos.ProofsB.SignCore.SgeSymbolJets
public import RieszChaos.ProofsB.SignCore.SgeSymbolLocal

@[expose] public section

open Set Filter
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The symbol estimates hold in every trial regime. -/
theorem sge_symbol_bounds (D : CutTrial) (J : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    SgeSymbolTarget D J κ := by
  obtain ⟨hsm,K,C,hC,hcase,hjet⟩ := sge_symbol_jets D J (show 0 < κ/2 by positivity)
  exact sge_symbol_local D J hκ hsm hC hcase hjet

#print axioms sge_symbol_bounds

end RieszChaos.ProofsB
