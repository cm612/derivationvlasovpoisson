module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

/-- Tonelli estimate for a transported density difference. The
pointwise temporal budget may fail on a single null exceptional set.
No integrability of the pointwise derivative uniformly in the
configuration is needed. -/
theorem w1_transport_L1_of_occupation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (a b C : ℝ) (hab : a≤b) (hC : 0≤C)
    (f g : α→ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (D : ℝ×α→ℝ≥0∞) (hDm : Measurable D)
    (hpoint : ∀ᵐ x ∂μ,ENNReal.ofReal |f x-g x|≤
      ∫⁻ s in Icc a b,D (s,x) ∂(volume : Measure ℝ))
    (hrow : ∀ s∈Icc a b,∫⁻ x,D (s,x) ∂μ≤ENNReal.ofReal C) :
    ∫ x,|f x-g x| ∂μ≤C*(b-a) := by
  have H : ∫⁻ x,ENNReal.ofReal |f x-g x| ∂μ≤ENNReal.ofReal (C*(b-a)) := by
    calc
      _ ≤ ∫⁻ x,∫⁻ s in Icc a b,D (s,x) ∂(volume : Measure ℝ) ∂μ := lintegral_mono_ae hpoint
      _ = ∫⁻ s in Icc a b,∫⁻ x,D (s,x) ∂μ ∂(volume : Measure ℝ) := by
        exact lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ).restrict (Icc a b))
          (f := fun x s=>D (s,x)) (hDm.comp measurable_swap).aemeasurable
      _ ≤ ∫⁻ _ in Icc a b,ENNReal.ofReal C ∂(volume : Measure ℝ) := by
        exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hrow)
      _ = _ := by rw [setLIntegral_const,Real.volume_Icc,←ENNReal.ofReal_mul hC]
  have hi : Integrable (fun x=>|f x-g x|) μ := (hf.sub hg).abs
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x=>abs_nonneg _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sub_nonneg.mpr hab))).1 H

/-- The on-trajectory fundamental theorem of calculus supplies
the pointwise input to the occupation estimate. The derivative
can be taken within the closed time interval, including its endpoints. -/
theorem w1_transport_pointwise_ftc (a b : ℝ) (hab : a≤b)
    (F G : ℝ→ℝ) (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ t∈Ioo a b,HasDerivAt F (G t) t) :
    ENNReal.ofReal |F b-F a|≤∫⁻ s in Icc a b,ENNReal.ofReal |G s| := by
  have hGint : IntervalIntegrable G volume a b := hG.intervalIntegrable_of_Icc hab
  have hftc : (∫ s in a..b,G s)=F b-F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hd hGint
  rw [←hftc]
  have H : |∫ s in a..b,G s|≤∫ s in a..b,|G s| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  refine (ENNReal.ofReal_le_ofReal H).trans ?_
  rw [intervalIntegral.integral_of_le hab]
  rw [ofReal_integral_eq_lintegral_ofReal hGint.abs.1 (ae_of_all _ fun s=>abs_nonneg _)]
  exact lintegral_mono_set Ioc_subset_Icc_self

end RieszChaos.ProofsB
