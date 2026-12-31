module

public import RieszChaos.ProofsB.Cut.SubMixtureE1
public import RieszChaos.ProofsB.Cut.SubMiddleAssemble

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos

theorem cut_sub_mix_e1_subcritical (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hα : D.α ≤ maxSubcriticalAlpha) :
    cut_sub_mix_e1_rows D cut_sub_midpoint_interval expScalesSubcritical := by
  refine cut_sub_mix_e1 D shellMidScaleDataSubcritical hm ha
    (hα.trans (by norm_num [maxSubcriticalAlpha])) (d := 73/1000) (by norm_num) (by norm_num) ?_ ?_
  · unfold maxSubcriticalAlpha at hα
    linarith
  · intro z hz
    rfl

theorem cut_sub_mix_e1_coulomb (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hα : D.α = 2) :
    cut_sub_mix_e1_rows D cut_coul_midpoint_window expScalesCoulomb := by
  refine cut_sub_mix_e1 D shellMidScaleDataCoulomb hm ha hα.le
    (d := 0) le_rfl (by norm_num) (by rw [hα]; norm_num) ?_
  intro z hz
  rfl

end RieszChaos.ProofsB
