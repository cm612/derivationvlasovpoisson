module

public import RieszChaos.Information.PosteriorDefs
public import RieszChaos.Setting.Linearised
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Fisher information is the Gram matrix of the pulled-back scores -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal NNReal

/-- No variation of the flow is needed to change the measure in the Fisher
integral. The linearised equation supplies the pulled-back score (w) separately. -/
theorem infoGram_fisher_pullback {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a : ℝ) (η : ParameterSpace ell) (μ : Measure Phase) (Φ : Phase ≃ᵐ Phase)
    (w : Fin ell → Phase → ℝ) (hg : Measurable (g η)) (hg₀ : ∀ z, 0 ≤ g η z)
    (hΦ : MeasurePreserving Φ μ (volume.withDensity (fun z => ENNReal.ofReal (g η z))))
    (hw : ∀ i, (fun z => fisherScore g a η (Φ z) i) =ᵐ[μ] w i) :
    fisherMatrix g a η = fun i j => ∫ z, w i z * w j z ∂μ := by
  ext i j
  let h : Phase → ℝ := fun z => fisherScore g a η z i * fisherScore g a η z j
  have hρ : Measurable (fun z => Real.toNNReal (g η z)) := hg.real_toNNReal
  have he : (fun z => ENNReal.ofReal (g η z)) = fun z => (Real.toNNReal (g η z) : ℝ≥0∞) := rfl
  have hInt : ∫ z, h z ∂(volume.withDensity (fun z => ENNReal.ofReal (g η z))) =
      ∫ z, h z * g η z := by
    rw [he, integral_withDensity_eq_integral_smul hρ]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hg₀ z), smul_eq_mul, mul_comm]
  calc
    _ = ∫ z, h z ∂(volume.withDensity (fun z => ENNReal.ofReal (g η z))) := hInt.symm
    _ = ∫ z, h (Φ z) ∂μ := (hΦ.integral_comp' h).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hw i, hw j] with z hi hj
      exact congrArg₂ (· * ·) hi hj

end RieszChaos
