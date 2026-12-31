module

public import RieszChaos.ProofsB.Cut.CutMicroRows

/-! # The product law of the profile is dominated by that of the mixture

The weight of the envelope in the mixture is at most `N⁻²`, so that the density of `N` particles
loses at most the factor `(1 - N⁻²)⁻ᴺ ≤ 2`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

theorem psj_law_le (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval D.T) :
    productLaw D.g t N ≤ (2 : ℝ≥0∞) • productLaw (D.F N) t N := by
  sorry

theorem psj_law_integrable (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ}
    {t : ℝ} (ht : t ∈ profileTimeInterval D.T) {X : Config N → ℝ}
    (hX : Integrable X (productLaw (D.F N) t N)) :
    Integrable X (productLaw D.g t N) ∧
      configL1Norm D.g t X ≤ 2 * configL1Norm (D.F N) t X := by
  sorry

end RieszChaos.ProofsB
