module

public import RieszChaos.ProofsB.Cut.TreeIncidentScore
public import RieszChaos.ProofsB.Cut.TreeIncidentPolynomial
public import RieszChaos.ProofsB.Cut.PairUniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- E6a for the mixture regime of the trial law. -/
def cut_pair_tree_mixture : Prop := ∀ D : CutTrial,
  CutMixture D.α D.T D.g D.flow.Φ D.F →
  (∀ N, D.a N = velocityScore (D.F N)) →
  cut_uniform D (fun N => (signH D.row N * signRstar D.row N ^ (1 + (D.row.d:ℝ)))^2)
    fun n N s B => ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
      ∀ i j k l : Fin N, i < j → k < l → (i,j) ≠ (k,l) → ¬cut_pair_disjoint (i,j) (k,l) →
      let p := cut_pair_term D n N s w
      (∫ Z, p i j Z * p k l Z ∂productLaw (D.F N) s N) ≤ B

/-- The ordinary score and polynomial trials follow from the actual
incident chart. It suffices to prove E6a for mixture trials. -/
theorem cut_tree_cases : cut_pair_tree ↔ cut_pair_tree_mixture := by
  constructor
  · intro h D _ _
    exact h D
  · intro h D
    rcases D.regime with ⟨hF, hf, ⟨hs, ha⟩ | ⟨_, _, a, ha, heq⟩⟩ | ⟨hm, ha⟩
    · have H := cut_tree_incident_score D ⟨hs,hF,ha⟩
      unfold cut_uniform at H ⊢
      filter_upwards [H] with n H
      intro η hη
      obtain ⟨C,hC,H⟩ := H η hη
      refine ⟨C,hC,?_⟩
      filter_upwards [H] with N H
      intro s hs w hw hw' i j k l hij hkl hne hdis
      exact (le_abs_self _).trans (H s hs w hw hw' i j k l hij hkl hne hdis)
    · have H := cut_tree_incident_polynomial D hf hF ha heq
      unfold cut_uniform at H ⊢
      filter_upwards [H] with n H
      intro η hη
      obtain ⟨C,hC,H⟩ := H η hη
      refine ⟨C,hC,?_⟩
      filter_upwards [H] with N H
      intro s hs w hw hw' i j k l hij hkl hne hdis
      exact (le_abs_self _).trans (H s hs w hw hw' i j k l hij hkl hne hdis)
    · exact h D hm ha

end RieszChaos.ProofsB
