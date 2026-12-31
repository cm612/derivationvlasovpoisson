module

public import RieszChaos.ProofsB.Cut.ChargeCases
public import RieszChaos.ProofsB.Cut.PathConsequences
public import RieszChaos.ProofsB.Cut.PathTreeCharge
public import RieszChaos.ProofsB.Cut.PathTreeIncident

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_path_E7 (hs : cut_signed_rows) (hreg : cut_forest_mixture cut_moving_regular_at)
    (hg : ∀ D, cut_mix_good_at D) (hb : cut_forest_mixture cut_path_score_at) :
    cut_E7 := by
  refine cut_charge_cases hs hreg (cut_path_consequences hg hb).2.2.2 ?_ ?_
  · intro D hm ha
    obtain ⟨he,hl,hL,hA,hT⟩ := cut_path_inputs D hm (hg D) (hb D hm ha)
    exact cut_path_tree_incident D he hl hL hA hT
  · intro D hm ha
    obtain ⟨he,hl,_,hA,hT⟩ := cut_path_inputs D hm (hg D) (hb D hm ha)
    exact cut_path_charge_disjoint D he hl hA hT

end RieszChaos.ProofsB
