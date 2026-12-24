module
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace ChaosF.S6
open MeasureTheory Set

/-- Take the cancellation conditional on the other endpoint, then
integrate in time. No absolute values are put inside the cancelling
inner spatial integral. -/
theorem frozen_signed_time_assembly {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [SigmaFinite μ] [SigmaFinite τ]
    (G : (X×Y)×ℝ → ℝ) (hG : Integrable G ((μ.prod ν).prod τ))
    (g : ℝ → ℝ) (hg : Integrable g τ)
    (hbound : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν, |∫ x, G ((x,y),t) ∂μ| ≤ g t) :
    |∫ xy, (∫ t, G (xy,t) ∂τ) ∂(μ.prod ν)| ≤ ∫ t, g t ∂τ := by
  have hsec : ∀ᵐ t ∂τ, Integrable (fun xy : X×Y => G (xy,t)) (μ.prod ν) :=
    hG.swap.prod_right_ae
  rw [integral_integral_swap (f := fun xy t => G (xy,t)) hG]
  have hf : Integrable (fun t => ∫ xy, G (xy,t) ∂(μ.prod ν)) τ := hG.integral_prod_right
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae hf.abs hg ?_)
  filter_upwards [hsec,hbound] with t hi ht
  rw [integral_prod_symm _ hi]
  have hleft := hi.integral_prod_right
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono_ae hleft.abs (integrable_const (g t)) ht).trans_eq (by simp))

end ChaosF.S6
