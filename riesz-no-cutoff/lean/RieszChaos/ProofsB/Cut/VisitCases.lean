module

public import RieszChaos.ProofsB.Cut.ForestVisitPolynomial
public import RieszChaos.ProofsB.Cut.VisitAssembly

@[expose] public section
namespace RieszChaos.ProofsB

def cut_visit_mixture : Prop := ∀ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F →
  (∀ N, D.a N = velocityScore (D.F N)) → cut_visit_at D

theorem cut_visit_cases (h : cut_visit_mixture) : cut_visit_tree := by
  intro D
  rcases D.regime with ⟨hF,hf,⟨hs,ha⟩ | ⟨_,_,a,ha,he⟩⟩ | ⟨hm,ha⟩
  · exact cut_visit_score D ⟨hs,hF,ha⟩
  · exact cut_visit_polynomial D hf hF ha he
  · exact h D hm ha

end RieszChaos.ProofsB
