module
public import RieszChaos.ProofsB.Cut.OuterMixRaw
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixIntegral
public import RieszChaos.ProofsB.Cut.OuterMixSoftCenter
public import RieszChaos.ProofsB.Cut.OuterMixScoreMean
public import RieszChaos.ProofsB.Cut.OuterMixScoreWindowClose
public import RieszChaos.ProofsB.Cut.OuterMixRestore

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_outer_mix_stage (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α ≤ maxSubcriticalAlpha) (ho : cut_outer_mix_triple D) :
    cut_sub_independent_input D := by
  have h2 := hα.trans (by norm_num [maxSubcriticalAlpha] : maxSubcriticalAlpha ≤ 2)
  have hc : cut_outer_soft_center_at D := cut_outer_soft_center D hm ha
  have hav : cut_outer_mix_mean_input D := cut_outer_soft_mean_bound D hm ha hα hc
  have hg : cut_outer_mix_grad_input D := cut_outer_mix_grad_integral D hm h2 ha
    (cut_mix_canonical_field_jet D hm le_rfl) (by norm_num : (0:ℝ) < 1/10000)
  have ht := cut_outer_mix_raw D hm ha hα hg hav ho
  exact cut_outer_mix_window_close D hm (cut_outer_mix_window_of_soft D h2 hm ha
    (cut_outer_mix_soft_window_of_target D hm ha hα hc ht))

end RieszChaos.ProofsB
