module

public import RieszChaos.ProofsB.ECTruncMeas

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- The restricted measurability formula for `t ∈ Icc s T`, discharged from
`exactCoulombTruncatedMeasurable_soft`. -/
theorem exactCoulombTruncatedMeasurable_restricted_soft
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
      AEMeasurable (fun Z : Config N =>
        exactCoulombBackwardErrorTruncated D T N s t Z) (productLaw f s N) := by
  filter_upwards [exactCoulombTruncatedMeasurable_soft D hTpos hT] with N hN
  intro s hs t ht
  exact hN s hs t ⟨hs.1.trans ht.1, ht.2.trans hT⟩

end RieszChaos.ProofsB
