module

public import RieszChaos.ProofsB.Cut.TreeRepAssemble
public import RieszChaos.ProofsB.Cut.ForestRepeatTail

@[expose] public section
namespace RieszChaos.ProofsB

/-- The actual repeated E5 bound holds for both ordinary regimes. -/
theorem cut_tree_repeated_ordinary (D : CutTrial) (hD : cut_forest_ordinary D) :
    cut_tree_repeated_at D :=
  cut_tree_repeated_of_tail D hD (fun hδ P => cut_forest_visit_square_tail D hD hδ P)

end RieszChaos.ProofsB
