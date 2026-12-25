module
public import ChaosF.Section6.Proofs.FrozenMeanFubini

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory ChaosF.S6

/-- Absolute first moment of a time-integrated pair variable from
absolute conditional moments on fixed time slices. Unlike signed
cancellation, this estimate uses the triangle inequality inside time. -/
theorem current_absolute_time_assembly {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] (τ : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite τ] (G : (X×Y)×ℝ→ℝ)
    (hG : Integrable G ((μ.prod ν).prod τ)) (g : ℝ→ℝ) (hg : Integrable g τ)
    (hbound : ∀ᵐ t ∂τ,∀ᵐ y ∂ν,(∫ x,|G ((x,y),t)| ∂μ)≤g t) :
    (∫ xy,|∫ t,G (xy,t) ∂τ| ∂(μ.prod ν))≤∫ t,g t ∂τ := by
  have h := frozen_signed_time_assembly μ ν τ (fun p=>|G p|) hG.abs g hg (by
    filter_upwards [hbound] with t ht
    filter_upwards [ht] with y hy
    rw [abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
    exact hy)
  rw [abs_of_nonneg (integral_nonneg fun _=>integral_nonneg fun _=>abs_nonneg _)] at h
  exact (integral_mono hG.integral_prod_left.abs hG.abs.integral_prod_left
    (fun _=>abs_integral_le_integral_abs)).trans h

end ChaosF.Proofs
