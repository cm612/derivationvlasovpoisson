module

public import RieszChaos.ProofsB.Cut.PathInputs
public import RieszChaos.ProofsB.Cut.PathSingle
public import RieszChaos.ProofsB.Cut.PathDistinct
public import RieszChaos.ProofsB.Cut.RepCases

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_path_consequences (hg : ∀ D, cut_mix_good_at D)
    (hb : cut_forest_mixture cut_path_score_at) :
    cut_E1_mixture ∧ cut_forest_mixture cut_forest_distinct_at ∧
      cut_forest_mixture cut_tree_repeated_at ∧ cut_forest_mixture cut_row_single_at := by
  have h D hm ha := cut_path_inputs D hm (hg D) (hb D hm ha)
  refine ⟨?_,?_,?_,?_⟩
  · intro D hm ha
    obtain ⟨he,hl,hL,hA,hT⟩ := h D hm ha
    exact cut_path_E1 D he hl hL hA hT
  · intro D hm ha
    obtain ⟨he,hl,_,hA,hT⟩ := h D hm ha
    exact cut_path_distinct D he hl hA hT
  · intro D hm ha
    obtain ⟨he,hl,hL,hA,hT⟩ := h D hm ha
    exact cut_path_repeated_of_tail D he hl hL
      (fun hδ P => cut_path_visit_square_tail D hA hT hδ P)
  · intro D hm ha
    obtain ⟨_,_,_,hA,hT⟩ := h D hm ha
    exact cut_path_single D hA hT

end RieszChaos.ProofsB
