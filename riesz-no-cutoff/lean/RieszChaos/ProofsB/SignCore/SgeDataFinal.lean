module

public import RieszChaos.ProofsB.SignCore.SgePathFinal
public import RieszChaos.ProofsB.SignCore.SgeFactorLog
public import RieszChaos.ProofsB.SignCore.SgeDataTarget

/-! # The endpoint and density input for all trial regimes -/
@[expose] public section
namespace RieszChaos.ProofsB

theorem sge_data_target (D : CutTrial) : sgm_data D :=
  sge_data_of_path D (fun J {_} h => sge_factor_trial_log D J h) (sge_path_target D) (sge_nbhd D)

#print axioms sge_data_target
end RieszChaos.ProofsB
