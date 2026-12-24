module
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace ChaosF.S6
open MeasureTheory Set
open scoped ENNReal

/-- A pointwise work majorant supported on a time window gives an
integral bound on its intersection with the interval of integration.
The nonnegative majorant need not be integrable on an individual path. -/
theorem restore_window_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J H : Set X) (hJ : MeasurableSet J) (hH : MeasurableSet H)
    (f : X → ℝ) (hf : IntegrableOn f J μ) (G : X → ℝ≥0∞) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hpoint : ∀ t ∈ J, ENNReal.ofReal |f t| ≤ H.indicator (fun t => B*G t) t) :
    ENNReal.ofReal |∫ t in J, f t ∂μ| ≤ B * ∫⁻ t in J ∩ H, G t ∂μ := by
  have hnorm : |∫ t in J, f t ∂μ| ≤ ∫ t in J, ‖f t‖ ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ.restrict J) f)
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm (ae_of_all _ fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫⁻ t in J, H.indicator (fun t => B*G t) t ∂μ := by
      apply lintegral_mono_ae
      exact (ae_restrict_iff' hJ).mpr (ae_of_all _ fun t ht => by
        simpa only [Real.norm_eq_abs] using hpoint t ht)
    _ = ∫⁻ t in J ∩ H, B*G t ∂μ := by
      rw [lintegral_indicator hH,Measure.restrict_restrict hH,inter_comm]
    _ = _ := lintegral_const_mul' B G hB

end ChaosF.S6
