module

public import RieszChaos.ProofsB.InfoGram.WithinIntegralDerivative

/-! # The derivative of a probability density has exactly zero mass on the segment -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem infoGram_within_mass_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {U : Set ℝ} {a : ℝ} (hU : Convex ℝ U) (ha : a∈U) (hu : UniqueDiffWithinAt ℝ U a)
    (F F' : ℝ→Ω→ℝ) (B : Ω→ℝ) (hB : Integrable B μ)
    (hi : ∀ η∈U,Integrable (F η) μ) (hMass : ∀ η∈U,(∫ p,F η p ∂μ)=1)
    (hD : ∀ᵐ p ∂μ,∀ η∈U,HasDerivWithinAt (fun ξ=>F ξ p) (F' η p) U η)
    (hBound : ∀ᵐ p ∂μ,∀ η∈U,‖F' η p‖ ≤ B p) :
    (∫ p,F' a p ∂μ)=0 := by
  have H := infoGram_within_integral_derivative μ hU ha F F' B hB hi hD hBound
  have H₀ : HasDerivWithinAt (fun η=>∫ p,F η p ∂μ) 0 U a :=
    (hasDerivWithinAt_const a U (1:ℝ)).congr_of_mem hMass ha
  exact H.derivWithin hu |>.symm.trans (H₀.derivWithin hu)

end RieszChaos.ProofsB
