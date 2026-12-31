module

public import RieszChaos.ProofsB.Cut.DiscardPolynomial
public import RieszChaos.ProofsB.Cut.DiscardScore

@[expose] public section
namespace RieszChaos.ProofsB

def cut_discard_mixture : Prop := ∀ D : CutTrial,
  CutMixture D.α D.T D.g D.flow.Φ D.F → (∀ N, D.a N = velocityScore (D.F N)) →
    cut_discard_at D

/-- Both fixed-law cases of E8b follow from the four discard moment
estimates, leaving only the transported mixture. -/
theorem cut_discard_mixture_cases : cut_E8b ↔ cut_discard_mixture := by
  constructor
  · intro h D _ _
    exact h D
  · intro h D
    rcases D.regime with ⟨hF,hb,hscore | hpoly⟩ | ⟨hm,ha⟩
    · exact cut_discard_score D ⟨hscore.1,hF,hscore.2⟩
    · obtain ⟨_, _, b, hbpoly, haeq⟩ := hpoly
      exact cut_discard_polynomial D hb hF hbpoly haeq
    · exact h D hm ha

end RieszChaos.ProofsB
