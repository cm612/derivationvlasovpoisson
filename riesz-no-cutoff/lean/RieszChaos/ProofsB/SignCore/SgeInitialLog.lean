module

public import RieszChaos.ProofsB.SignCore.SgeLogRelative
public import RieszChaos.ProofsB.SignCore.SgeMixInitial

/-! # The initial log estimates for the positive mixture -/
@[expose] public section
namespace RieszChaos.ProofsB

theorem sge_initial_log (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    SgeInitialLog D :=
  sge_initial_log_of_relative D (fun n {_} h => sge_mix_initial D hm n h)

#print axioms sge_initial_log
end RieszChaos.ProofsB
