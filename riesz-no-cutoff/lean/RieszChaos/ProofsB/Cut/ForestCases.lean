module

public import RieszChaos.ProofsB.Cut.ForestDistinct

@[expose] public section
namespace RieszChaos.ProofsB

def cut_forest_mixture (P : CutTrial → Prop) : Prop :=
  ∀ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F →
    (∀ N, D.a N = velocityScore (D.F N)) → P D

theorem cut_forest_cases {P : CutTrial → Prop}
    (ho : ∀ D, cut_forest_ordinary D → P D) (hm : cut_forest_mixture P) :
    ∀ D, P D := by
  intro D
  rcases D.regime with ⟨hF,hf,h|h⟩|⟨hg,ha⟩
  · exact ho D (Or.inl ⟨h.1,hF,h.2⟩)
  · exact ho D (Or.inr ⟨hF,hf,h.2.2⟩)
  · exact hm D hg ha

theorem cut_forest_distinct_cases (hm : cut_forest_mixture cut_forest_distinct_at) :
    cut_triple_distinct_forest := cut_forest_cases cut_forest_distinct hm

end RieszChaos.ProofsB
