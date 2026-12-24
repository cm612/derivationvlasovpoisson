module
public import RieszChaos.Proofs.PosteriorLocalMoment

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem mixture_test_moment {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (f : X → Z → ℝ≥0∞) (hF : Measurable (Function.uncurry f))
    (v : X → ℝ≥0∞) (hv : Measurable v) (A : ℝ≥0∞)
    (hrow : ∀ z, (∫⁻ x, f x z*v x ∂μ) ≤ A*(∫⁻ x, f x z ∂μ)) :
    (∫⁻ x, (∫⁻ z, f x z ∂ν)*v x ∂μ) ≤ A*(∫⁻ x, ∫⁻ z, f x z ∂ν ∂μ) := by
  have hm : Measurable (Function.uncurry fun x z => f x z*v x) := hF.mul (hv.comp measurable_fst)
  calc
    _ = ∫⁻ x, ∫⁻ z, f x z*v x ∂ν ∂μ := by
      apply lintegral_congr
      intro x
      exact (lintegral_mul_const _ (hF.comp (measurable_prodMk_left (x := x)))).symm
    _ = ∫⁻ z, ∫⁻ x, f x z*v x ∂μ ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ z, A*(∫⁻ x, f x z ∂μ) ∂ν := lintegral_mono hrow
    _ = A*(∫⁻ z, ∫⁻ x, f x z ∂μ ∂ν) := lintegral_const_mul _ hF.lintegral_prod_left'
    _ = _ := by rw [←lintegral_lintegral_swap hF.aemeasurable]

theorem mixture_density_affinity_test {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (f : X → Z → ℝ≥0∞) (g : X → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable g)
    (φ : X → ℝ) (hφ : Measurable φ) (T A₀ A₁ α : ℝ≥0∞)
    (hP : ∀ z, (∫⁻ x, f x z*ENNReal.ofReal (Real.exp (φ x)) ∂μ) ≤
      T*A₀*(∫⁻ x, f x z ∂μ))
    (hQ : (∫⁻ x, g x*ENNReal.ofReal (Real.exp (-φ x)) ∂μ) ≤ T*A₁*(∫⁻ x, g x ∂μ))
    (hα : A₀^((1:ℝ)/2)*A₁^((1:ℝ)/2)≤α) :
    (∫⁻ x, (∫⁻ z, f x z ∂ν)^((1:ℝ)/2)*g x^((1:ℝ)/2) ∂μ) ≤
      T*α*(∫⁻ x, ∫⁻ z, f x z ∂ν ∂μ)^((1:ℝ)/2)*(∫⁻ x, g x ∂μ)^((1:ℝ)/2) := by
  let v := fun x => ENNReal.ofReal (Real.exp (φ x))
  let w := fun x => ENNReal.ofReal (Real.exp (-φ x))
  have hv : Measurable v := ENNReal.measurable_ofReal.comp hφ.exp
  have hF : Measurable (fun x => ∫⁻ z, f x z ∂ν) := hf.lintegral_prod_right'
  have htest := density_test_bound μ (fun x => ∫⁻ z, f x z ∂ν) g φ hF hg hφ
  refine htest.trans ?_
  have hP' := mixture_test_moment μ ν f hf v hv (T*A₀) hP
  calc
    _ ≤ (T*A₀*(∫⁻ x, ∫⁻ z, f x z ∂ν ∂μ))^((1:ℝ)/2)*
         (T*A₁*(∫⁻ x, g x ∂μ))^((1:ℝ)/2) := by gcongr
    _ = T*(A₀^((1:ℝ)/2)*A₁^((1:ℝ)/2))*(∫⁻ x, ∫⁻ z, f x z ∂ν ∂μ)^((1:ℝ)/2)*(∫⁻ x, g x ∂μ)^((1:ℝ)/2) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1:ℝ)/2)]
      rw [show T^((1:ℝ)/2)*A₀^((1:ℝ)/2)*(∫⁻ x, ∫⁻ z, f x z ∂ν ∂μ)^((1:ℝ)/2)*
        (T^((1:ℝ)/2)*A₁^((1:ℝ)/2)*(∫⁻ x, g x ∂μ)^((1:ℝ)/2)) =
        (T^((1:ℝ)/2)*T^((1:ℝ)/2))*(A₀^((1:ℝ)/2)*A₁^((1:ℝ)/2))*
        (∫⁻ x, ∫⁻ z, f x z ∂ν ∂μ)^((1:ℝ)/2)*(∫⁻ x, g x ∂μ)^((1:ℝ)/2) by ac_rfl,
        ←ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := by gcongr

end RieszChaos.Proofs
