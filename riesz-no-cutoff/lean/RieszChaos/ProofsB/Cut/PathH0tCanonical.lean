module

public import RieszChaos.ProofsB.Cut.PathH0tCases
public import RieszChaos.ProofsB.Cut.PathFlat
public import RieszChaos.ProofsB.Cut.MixGrowth

@[expose] public section
namespace RieszChaos.ProofsB

open Filter

/-- The canonical transported mixture supplies all the fixed-N
regularity and growth data for joint transport integrability. -/
theorem cut_path_transport_mixture_canonical :
    cut_forest_mixture cut_path_transport_mixture_data := by
  intro D hm ha
  let hf := cut_mix_flat D hm
  obtain ⟨K,hK⟩ := RieszChaos.FlatM4.pr_G_fderiv_bound D.hα hf
  obtain ⟨C,hC,HC⟩ := cut_mix_score_growth D hm ha (show (0:ℝ) < 1 by norm_num)
  refine ⟨cut_path_flow_all D,?_,?_⟩
  · exact cut_path_independent_jet_spatial_field D
      (RieszChaos.FlatM4.pr_G_continuous D.hα hf)
      (fun t x => (RieszChaos.FlatM4.pr_G_hasFDerivAt D.hα hf t x).differentiableAt)
      (RieszChaos.FlatM4.pr_G_fderiv_continuous D.hα hf) K K.property hK
  · filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N H hN
    exact ⟨cut_path_symbol_all D N hN,cut_path_score_jet_uniform D (by positivity) H⟩

end RieszChaos.ProofsB
