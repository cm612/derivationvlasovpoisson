module

public import RieszChaos.ProofsB.Cut.DiscardMixtureBounds
public import RieszChaos.ProofsB.Cut.MixGrowth

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_discard_mixture_proof : cut_discard_mixture := by
  apply cut_discard_mixture_of_ratios
  intro D hm ε hε
  exact cut_mix_density_ratios D hm hε

theorem cut_E8b_proof : cut_E8b :=
  cut_discard_mixture_cases.mpr cut_discard_mixture_proof

end RieszChaos.ProofsB
