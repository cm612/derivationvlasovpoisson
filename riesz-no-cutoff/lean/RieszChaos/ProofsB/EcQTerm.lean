module

public import RieszChaos.ProofsB.EcQMeas
public import RieszChaos.ProofsB.M2TruncatedL2Reduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- **First component of `EcGlobalTermMeasurable`.**  The truncated terminal
supremum `y ↦ sup_{r ∈ [s,T]} ofReal |E^trunc_{s,r}(y)|` is measurable for
eventually all `N`, given the time continuity `ExactCoulombTruncatedContinuity`
(input (3)).  Measurability in `y` is proved (`ecq_truncatedMeasurable_strong`),
so only the continuity input is needed. -/
theorem ecq_truncInnerSup_measurable
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hCont : ExactCoulombTruncatedContinuity D T) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun y : Config N =>
        exactCoulombBackwardErrorTruncatedInnerSup D T N s y) := by
  filter_upwards [ecq_truncatedMeasurable_strong D hTpos hT, hCont] with N hM hC
  intro s hs
  unfold exactCoulombBackwardErrorTruncatedInnerSup
  refine ecq_sSup_window_measurable s T
    (fun y t => exactCoulombBackwardErrorTruncated D T N s t y)
    (fun y => hC s hs y) ?_
  intro t ht
  exact hM s hs t ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩

end RieszChaos.ProofsB
