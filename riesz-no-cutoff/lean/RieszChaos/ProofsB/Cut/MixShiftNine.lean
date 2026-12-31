module
public import RieszChaos.ProofsB.Cut.MixShiftFour
public import RieszChaos.ProofsB.Cut.MixShiftN5Closed
public import RieszChaos.ProofsB.Cut.MixShiftN8Closed
public import RieszChaos.ProofsB.Cut.MixDAUniform
public import RieszChaos.ProofsB.Cut.MixJetE2U

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem cut_mix_shift_of_complement (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα2 : D.α ≤ 2) (hdα : ∀ z ∈ K, (sc z).d ≤ 2-D.α)
    (hc : ∀ sourceJ : Bool, cut_mix_shift_part D K sc (if sourceJ then 5 else 4)) :
    ∀ m, cut_mix_shift_part D K sc m := by
  obtain ⟨h₆,h₇,h₉,h₁₀⟩ := cut_mix_shift_four D hsc hm ha hα2 hdα
  intro m
  fin_cases m
  · exact cut_mix_N5_drift_closed D hm ha hα2 hsc hdα
  · exact cut_mix_N5_spatial_closed D hm ha hα2 hsc hdα
  · exact cut_mix_E2_U D hm ha hα2 hsc hdα
  · exact cut_mix_shift_DA D hsc hm ha hα2 hdα
  · exact hc false
  · exact hc true
  · exact h₆
  · exact h₇
  · exact cut_mix_N8_closed D hm ha hα2 hsc hdα
  · exact h₉
  · exact h₁₀

end RieszChaos.ProofsB
