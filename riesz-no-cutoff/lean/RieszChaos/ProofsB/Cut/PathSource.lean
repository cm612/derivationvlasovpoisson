module

public import RieszChaos.ProofsB.Cut.MixSource
public import RieszChaos.ProofsB.Cut.PathInputs

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_path_source (hb : cut_forest_mixture cut_path_score_at) : cut_E8source := by
  apply cut_source_of_mixture_envelope
  apply cut_source_mixture_envelope_of_score
  intro D hm ha
  obtain ⟨C,hC,H⟩ := hb D hm ha (show (0:ℝ) < 1/200 by norm_num)
  exact ⟨C,hC,H.mono fun _ h t ht => (h t ht).1⟩

end RieszChaos.ProofsB
