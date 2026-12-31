module

public import RieszChaos.ProofsB.Cut.OuterMixScoreWindow
public import RieszChaos.ProofsB.Cut.OuterMixScoreSSC

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_outer_mix_soft_window_of_target (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α ≤ maxSubcriticalAlpha) (hc : cut_outer_soft_center_at D)
    (hT : cut_outer_mix_target D) : cut_outer_soft_window D := by
  refine cut_outer_mix_soft_window_of_ssc D hm ha hα hc hT ?_
  intro N hN a r h C hA hAR hh hC hB
  exact cut_outer_mix_soft_ssc D hm ha hN hA hAR hh hC hB

end RieszChaos.ProofsB
