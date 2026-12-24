module
public import RepulsiveChaos.Final.Proofs.LikelihoodStop
public import RepulsiveChaos.Final.Proofs.ConclusionCore

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory InformationTheory Set Filter Topology Classical
open scoped ENNReal

theorem expected_likelihood_bound (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N ≤ C*likelihoodScale δ N := by
  exact expected_likelihood_bound_of_stop δ σ T pad Cdata cdata hδ hδ' hσ hσ'
    (likelihood_stop_removed_assembly δ σ T pad Cdata cdata hδ hδ' hσ hσ')

theorem repulsive_main_from_plan_assembly (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  exact repulsive_main_from_plan_of_stop δ σ T pad Cdata cdata hδ hδ' hσ hσ' hT hpad hC hc
    (likelihood_stop_removed_assembly δ σ T pad Cdata cdata hδ hδ' hσ hσ')

end RepulsiveChaos.FinalProofs
