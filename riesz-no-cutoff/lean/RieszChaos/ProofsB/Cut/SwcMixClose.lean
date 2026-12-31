module

public import RieszChaos.ProofsB.Cut.SwcMixCases
public import RieszChaos.ProofsB.Cut.MixGrowth

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

/-- E3 on the mixture branch, with its good-event probability input. -/
theorem cut_swc_mixture_of_good (hg : ∀ D, cut_mix_good_at D) :
    cut_forest_mixture cut_swc_at := by
  apply cut_swc_mixture_of_bounds hg
  intro D hm ha ε hε
  obtain ⟨L,hL,H⟩ := cut_mix_score_growth D hm ha hε
  refine ⟨L,hL,?_⟩
  filter_upwards [H] with N H
  exact fun t ht => (H t ht).1

theorem cut_E3_of_mix_good (hg : ∀ D, cut_mix_good_at D) : cut_E3 :=
  cut_swc_cases (cut_swc_mixture_of_good hg)

end RieszChaos.ProofsB
