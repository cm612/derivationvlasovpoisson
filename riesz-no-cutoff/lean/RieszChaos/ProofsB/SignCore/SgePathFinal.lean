module
public import RieszChaos.ProofsB.SignCore.SgePathFinalCore
public import RieszChaos.ProofsB.SignCore.SgeNbhd

@[expose] public section
namespace RieszChaos.ProofsB

theorem sge_path_target (D : CutTrial) : SgePathTarget D :=
  sge_path_target_of_nbhd D (sge_nbhd D) (fun κ p x => sge_contract κ p x)

#print axioms sge_path_target

end RieszChaos.ProofsB
