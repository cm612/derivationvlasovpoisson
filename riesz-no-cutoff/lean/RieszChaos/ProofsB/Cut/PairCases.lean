module

public import RieszChaos.ProofsB.Cut.PairUniform
public import RieszChaos.ProofsB.Cut.TreeIncidentScore

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

def cut_pair_tree_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => (signH D.row N * signRstar D.row N ^ (1 + (D.row.d:ℝ)))^2)
    fun n N s B => ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
      ∀ i j k l : Fin N, i < j → k < l → (i,j) ≠ (k,l) → ¬cut_pair_disjoint (i,j) (k,l) →
      let p := cut_pair_term D n N s w
      (∫ Z, p i j Z * p k l Z ∂productLaw (D.F N) s N) ≤ B

theorem cut_pair_cases (h : ∀ D, ¬ cut_is_score D → cut_pair_tree_at D) : cut_pair_tree := by
  intro D
  by_cases hD : cut_is_score D
  · filter_upwards [cut_tree_incident_score D hD] with n hn
    intro η hη
    obtain ⟨K,hK,H⟩ := hn η hη
    refine ⟨K,hK,?_⟩
    filter_upwards [H] with N hN
    intro s hs w hw hb i j k l hij hkl hne hd
    exact (le_abs_self _).trans (hN s hs w hw hb i j k l hij hkl hne hd)
  · exact h D hD

end RieszChaos.ProofsB
