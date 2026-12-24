module
public import RepulsiveChaos.Restart.Rest.Canonical.Moments
public import RepulsiveChaos.Restart.Rest.Canonical.RowsCore

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- CP5. One row omission applied to the sum of the absolute primitives.
Both the pointwise supremum and N times the row mean are bounded by
a common envelope of scale L D N^(-δ/12). -/
theorem canonical_rows (δ σ T pad Cdata cdata a₀ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∃ removed : Config N → Finset (Fin N), (∀ i, MeasurableSet {Z | i ∈ removed Z}) ∧
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        ((removed Z).card:ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z),
          (|primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t (Z i) (Z j)| +
            avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t (Z i) (Z j)|)) ≤
          spacingD N*(N:ℝ)^(-γ) := by
  exact canonical_rows_of_moments δ σ T pad Cdata cdata a₀ χ hχ hδ hδ' hσ hσ' ha₀
    (near_primitive_moments δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ')

end RepulsiveChaos.RestartRest
