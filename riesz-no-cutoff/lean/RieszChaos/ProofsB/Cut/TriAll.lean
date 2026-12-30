module

public import RieszChaos.ProofsB.Cut.TriOrdinaryE2
public import RieszChaos.ProofsB.Cut.TriPolynomialE2

@[expose] public section

namespace RieszChaos.ProofsB

/-- The ordinary sampling regimes use the verified charts. The
mixture regime is the remaining input for the exact E2 statement. -/
theorem cut_tri_E2_of_mixture_conditional
    (h : ∀ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F →
      (∀ N, D.a N = velocityScore (D.F N)) → cut_tri_restriction_input D) :
    cut_E2 := by
  apply cut_tri_assemble_conditional
  intro D
  rcases D.regime with ⟨hF,hg,hscore | hpoly⟩ | ⟨hm,ha⟩
  · exact cut_tri_ordinary_E2 D ⟨hscore.1,hF,hscore.2⟩
  · obtain ⟨a,ha,heq⟩ := hpoly.2.2
    exact cut_tri_polynomial_E2 D hg hF ha heq
  · exact h D hm ha

end RieszChaos.ProofsB
