module

public import RieszChaos.ProofsB.Cut.MixComplementPart
public import RieszChaos.ProofsB.Cut.MixComplementN7UniformFirst
public import RieszChaos.ProofsB.Cut.MixComplementN7UniformSecond

@[expose] public section
namespace RieszChaos.ProofsB

open Set

theorem cut_mix_complement_part (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα₂ : D.α ≤ 2) (hdα : ∀ z ∈ K, (sc z).d ≤ 2-D.α) (sourceJ : Bool) :
    cut_mix_shift_part D K sc (if sourceJ then 5 else 4) := by
  apply cut_mix_complement_part_of_N7 D hsc hm ha hα₂ hdα sourceJ
  cases sourceJ
  · exact cut_mix_complement_N7_uniform_first hsc D hm ha hα₂ hdα
  · exact cut_mix_complement_N7_uniform_second hsc D hm ha hα₂ hdα

end RieszChaos.ProofsB
