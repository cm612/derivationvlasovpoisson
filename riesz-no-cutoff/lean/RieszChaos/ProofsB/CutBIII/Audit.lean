module

public import RieszChaos.ProofsB.CutBIII.TrialMain
public import RieszChaos.ProofsB.CutBIII.TailBound

/-! Axiom audit for the m4/m5 deliverables. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RieszChaos.ProofsB.CutBIII

#print axioms m4_bad_bound_of_cutTrial
#print axioms cut_badPart_starBound_of_badProb_trial
#print axioms cut_LT_crude_poly_uniform_trial
#print axioms PB.exists_testedVariationTs_bound_trial
#print axioms PB.derivWithin_testedPath_bound_poly
#print axioms cutSymbolGrowth_of_cutTrial
#print axioms cutLawDecay_of_cutTrial
#print axioms m5_tail_bound_of_cutTrial

end RieszChaos.ProofsB.CutBIII
