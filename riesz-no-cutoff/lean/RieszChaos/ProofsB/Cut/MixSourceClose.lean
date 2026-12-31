module

public import RieszChaos.ProofsB.Cut.MixGrowth
public import RieszChaos.ProofsB.Cut.MixSource

@[expose] public section
namespace RieszChaos.ProofsB

open Filter

theorem cut_source_mixture_envelope_proof : cut_source_mixture_envelope := by
  apply cut_source_mixture_envelope_of_score
  intro D hm ha
  obtain ⟨C,hC,H⟩ := cut_mix_score_growth D hm ha (ε := (1:ℝ)/200) (by norm_num)
  exact ⟨C,hC,H.mono fun _ H t ht => (H t ht).1⟩

theorem cut_E8source_proof : cut_E8source :=
  cut_source_of_mixture_envelope cut_source_mixture_envelope_proof

end RieszChaos.ProofsB
