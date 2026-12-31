module
public import RieszChaos.ProofsB.Cut.MixShiftNine
public import RieszChaos.ProofsB.Cut.MixComplementClose
public import RieszChaos.ProofsB.Cut.MixNineClose

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem cut_mix_shift_all (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα2 : D.α ≤ 2) (hdα : ∀ z ∈ K, (sc z).d ≤ 2-D.α) :
    ∀ m, cut_mix_shift_part D K sc m :=
  cut_mix_shift_of_complement D hsc hm ha hα2 hdα
    (cut_mix_complement_part D hsc hm ha hα2 hdα)

theorem cut_mix_subcritical_middle :
    cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D) := by
  apply cut_nine_subcritical_close
  apply cut_nine_subcritical_of_parts
  intro D hm ha _ hα
  have hα2 : D.α ≤ 2 := hα.trans (by norm_num [maxSubcriticalAlpha])
  apply cut_mix_shift_all D shellMidScaleDataSubcritical hm ha hα2
  intro z hz
  change 73/1000 ≤ 2-D.α
  unfold maxSubcriticalAlpha at hα
  linarith

theorem cut_mix_coul_middle : cut_coul_mixture_midpoint := by
  apply cut_nine_mixture_close
  apply cut_nine_mixture_of_parts
  intro D hm ha hα _
  apply cut_mix_shift_all D shellMidScaleDataCoulomb hm ha hα.le
  intro z hz
  change 0 ≤ 2-D.α
  linarith

end RieszChaos.ProofsB
