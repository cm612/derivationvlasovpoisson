module

public import ChaosF.Section7.SignedDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace ChaosF.S7
open MeasureTheory S6

/-- A displacement-sensitive pointwise cap and the absolute first
moment directly give the frozen second moment. There is no need to
separate the two displacements when the target already uses their sum. -/
theorem signed_incr_variance_from_absolute {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (Xval : X → ℝ)
    (hm : AEMeasurable Xval μ)
    (C₁ C₂ q R ε d : ℝ) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (hq : 0≤q) (hd : 0≤d)
    (hcap : ∀ᵐ x ∂μ, |Xval x| ≤ C₂*(q/ε^2*d))
    (hmean : (∫ x, |Xval x| ∂μ) ≤ C₁*(q/R^2*d)) :
    (∫ x, Xval x^2 ∂μ) ≤ (C₁*C₂)*(q/ε^2*(q/R^2)*d^2) := by
  let B := C₂*(q/ε^2*d)
  have hB : 0≤B := by unfold B; positivity
  have hi : Integrable Xval μ := (integrable_const B).mono' hm.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using hcap)
  have hb (x : X) (hx : |Xval x|≤B) : Xval x^2 ≤ B*|Xval x| := by
    simpa only [←pow_two,sq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg (Xval x))
  have hv : ∀ᵐ x ∂μ, Xval x^2 ≤ B*|Xval x| := hcap.mono hb
  have hI : Integrable (fun x => Xval x^2) μ := by
    apply (hi.abs.const_mul B).mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [hv] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ∫ x, B*|Xval x| ∂μ := integral_mono_ae hI (hi.abs.const_mul B) hv
    _ = B*(∫ x, |Xval x| ∂μ) := integral_const_mul _ _
    _ ≤ B*(C₁*(q/R^2*d)) := mul_le_mul_of_nonneg_left hmean hB
    _ = _ := by unfold B; ring

end ChaosF.S7
