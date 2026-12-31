module

public import RieszChaos.ProofsB.SignCore.SgeDataFinal
public import RieszChaos.ProofsB.SignCore.SgeFactorTarget

/-! # The three analytic inputs to the signed cancellation argument -/
@[expose] public section
namespace RieszChaos.ProofsB

theorem sge_factor_target (D : CutTrial) : sgm_factor D :=
  sge_factor_of_path D (sge_path_target D) (sge_nbhd D)

theorem sge_trial_inputs (D : CutTrial) : sgm_nbhd D ∧ sgm_data D ∧ sgm_factor D :=
  ⟨sge_nbhd D, sge_data_target D, sge_factor_target D⟩

#print axioms sge_nbhd
#print axioms sge_path_target
#print axioms sge_data_target
#print axioms sge_factor_target
#print axioms sge_trial_inputs

end RieszChaos.ProofsB
