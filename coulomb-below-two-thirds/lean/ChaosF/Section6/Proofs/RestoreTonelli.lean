module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open scoped ENNReal

/-- Transfer a nonnegative pointwise bound over a time window into
a conditional moment estimate. The conditional probability need
not give an a priori integrable majorant. -/
theorem restore_tonelli {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (T : Set ℝ) (hT : MeasurableSet T)
    (f : Ω → ℝ) (G : Ω × ℝ → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞)
    (hf : ∀ ω, ENNReal.ofReal |f ω| ≤ ∫⁻ t in T, G (ω,t) ∂volume)
    (hC : ∀ t ∈ T, (∫⁻ ω, G (ω,t) ∂μ) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) ≤ C * volume T := by
  calc
    _ ≤ ∫⁻ ω, (∫⁻ t in T, G (ω,t) ∂volume) ∂μ := lintegral_mono hf
    _ = ∫⁻ z, G z ∂(μ.prod (volume.restrict T)) := (lintegral_prod G hG.aemeasurable).symm
    _ = ∫⁻ t in T, (∫⁻ ω, G (ω,t) ∂μ) ∂volume := lintegral_prod_symm' G hG
    _ ≤ ∫⁻ _t in T, C := by
      apply lintegral_mono_ae
      exact (ae_restrict_iff' hT).mpr (ae_of_all _ hC)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

end ChaosF.S6
