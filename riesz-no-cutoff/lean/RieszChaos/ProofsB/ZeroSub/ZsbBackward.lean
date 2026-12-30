module

public import RieszChaos.ProofsB.ZeroSub.ZsbMean
public import RieszChaos.ProofsB.ZeroSub.ZsrArrayDuration

/-! # The backward equation and all four uniform estimates for the positive mixture -/
@[expose] public section

namespace RieszChaos.ProofsB

theorem zsb_backward {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (D : LinearisedData α T f) :
    ZsbBackward D (zsbF hα hf g) := by
  intro χ hχ
  obtain ⟨P,hP⟩ := zsb_array hα hf hg D hχ
  have hfix := zsb_array_fixed hα hf hg hχ hP
  have hd := zsr_array_duration hα hf hg hχ hP hfix
  exact ⟨P,zsb_regular_of_small hfix (zsb_small hα hf hg hχ hfix hd)⟩

#print axioms zsb_backward

end RieszChaos.ProofsB
