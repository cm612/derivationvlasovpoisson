module

public import ChaosF.Section7.Proofs.SignedTwoBallTime

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Multiply two occupations of the *same* source, then integrate the
source only once. This retains the joint two-time probability rather
than replacing it by independent marginals. -/
theorem signed_mixed_occupation {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) (σ : Measure α) (τ : Measure β)
    [SFinite μ] [SFinite σ] [SFinite τ]
    (A : Ω → α → ℝ≥0∞) (B : Ω → β → ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B)) :
    (∫⁻ z, (∫⁻ s, A z s ∂σ)*(∫⁻ t, B z t ∂τ) ∂μ) =
      ∫⁻ s, ∫⁻ t, ∫⁻ z, A z s*B z t ∂μ ∂τ ∂σ := by
  have hmB : Measurable (fun z => ∫⁻ t, B z t ∂τ) := hB.lintegral_prod_right'
  calc
    _ = ∫⁻ z, ∫⁻ s, A z s*(∫⁻ t, B z t ∂τ) ∂σ ∂μ := by
      apply lintegral_congr
      intro z
      exact (lintegral_mul_const _ (hA.comp (measurable_const.prodMk measurable_id))).symm
    _ = ∫⁻ s, ∫⁻ z, A z s*(∫⁻ t, B z t ∂τ) ∂μ ∂σ := by
      apply lintegral_lintegral_swap
      exact (hA.mul (hmB.comp measurable_fst)).aemeasurable
    _ = ∫⁻ s, ∫⁻ z, ∫⁻ t, A z s*B z t ∂τ ∂μ ∂σ := by
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro z
      exact (lintegral_const_mul _ (hB.comp (measurable_const.prodMk measurable_id))).symm
    _ = _ := by
      apply lintegral_congr
      intro s
      apply lintegral_lintegral_swap
      exact ((hA.comp (measurable_fst.prodMk measurable_const)).mul hB).aemeasurable

/-- The radial factors attached to a repeated source are paid by the
same-source double occupation mass. -/
theorem signed_mixed_shell_cost (y R : ℝ) (hy : 0 < y) (hR : 0 < R) :
    (min y R)^3*(max y R)^2/(y^2*R^3) ≤ 1 ∧
      (min y R)^3*(max y R)^2/(y^2*R) ≤ R^2 := by
  have h₁ : (min y R)^3*(max y R)^2 ≤ y^2*R^3 := by
    rcases le_total y R with hl | hl
    · rw [min_eq_left hl,max_eq_right hl]
      calc
        _ = y^2*R^2*y := by ring
        _ ≤ y^2*R^2*R := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = _ := by ring
    · rw [min_eq_right hl,max_eq_left hl,mul_comm]
  refine ⟨(div_le_one (by positivity)).mpr h₁,?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  convert h₁ using 1 <;> ring

end ChaosF.S7
