module

public import RieszChaos.ProofsB.M2FourthPair.PhysIncrement

set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc RieszChaos.ProofsB.SoftGrad

namespace RieszChaos.ProofsB.M2PairFourth


/-- The truncated quadratic pair average at terminal time `t` and initial time
`s`, as a function of the configuration (compatibility definition). -/
noncomputable def truncQuadPairAvg
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) : Config N → ℝ :=
  fun Z => pairKernelAverage
    (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z

/-- Literal predicate form of
`truncatedQuadraticFourthMomentIncrement_proved`: the explicit fourth-moment
increment hypothesis consumed by the `L⁴` dyadic chaining assembly. -/
theorem truncatedQuadraticFourthMomentIncrement_predicate_proved
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        (∫ Z : Config N,
            ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4)
            ∂(productLaw f s N))
          ≤ (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
              (t' - t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := truncatedQuadraticFourthMomentIncrement_proved D hTpos hT
  exact ⟨C, hC, h⟩

end RieszChaos.ProofsB.M2PairFourth
