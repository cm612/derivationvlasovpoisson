module

public import RieszChaos.ProofsB.ZeroSub.ZscRecenterLift

/-! # Uniform centering estimates for finite tensor approximants -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace RieszChaos.ProofsB

variable {ι : Type*}

noncomputable def zsc_tensor_sum (s : Finset ι) (a : ι → ℝ) (g : ι → Phase → ℝ)
    (x y : Phase) : ℝ :=
  ∑ i ∈ s, a i * (g i x * g i y)

theorem zsc_tensor_sum_measurable (s : Finset ι) (a : ι → ℝ) {g : ι → Phase → ℝ}
    (hm : ∀ i, Measurable (g i)) : Measurable (Function.uncurry (zsc_tensor_sum s a g)) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul
    (((hm i).comp measurable_fst).mul ((hm i).comp measurable_snd))

theorem zsc_tensor_sum_centre (μ : Measure Phase) [IsProbabilityMeasure μ]
    (s : Finset ι) (a : ι → ℝ) {g : ι → Phase → ℝ} (hg : ∀ i, Integrable (g i) μ)
    (hmean : ∀ i, ∫ x, g i x ∂μ = 0) :
    IsSeparatelyCentred μ (zsc_tensor_sum s a g) := by
  constructor <;> intro z
  · have h (i : ι) : Integrable (fun w => a i * (g i z * g i w)) μ :=
      ((hg i).const_mul _).const_mul _
    unfold zsc_tensor_sum
    rw [integral_finsetSum _ (fun i _ => h i)]
    simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  · have h (i : ι) : Integrable (fun w => a i * (g i w * g i z)) μ :=
      ((hg i).mul_const _).const_mul _
    unfold zsc_tensor_sum
    rw [integral_finsetSum _ (fun i _ => h i)]
    simp only [integral_const_mul, integral_mul_const, hmean, zero_mul, mul_zero, Finset.sum_const_zero]

theorem zsc_tensor_sum_recenter_bound (μ : Measure Phase)
    (s : Finset ι) (a C : ι → ℝ) {g : ι → Phase → ℝ} {η : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hC : ∀ i z, |g i z| ≤ C i)
    (hmean : ∀ i, |∫ z, g i z ∂μ| ≤ C i * η) (z w : Phase) :
    |zsc_tensor_sum s a (fun i => zsc_recenter μ (g i)) z w - zsc_tensor_sum s a g z w| ≤
      (∑ i ∈ s, |a i| * (3 * C i ^ 2)) * η := by
  unfold zsc_tensor_sum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (zsc_recenter_tensor_bound μ (hC i) (hC i) (hmean i) (hmean i) z w).trans ?_
  have hη : η ^ 2 ≤ η := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hη₁ hη₀
  nlinarith only [mul_le_mul_of_nonneg_left hη (sq_nonneg (C i))]

#print axioms zsc_tensor_sum_measurable
#print axioms zsc_tensor_sum_centre
#print axioms zsc_tensor_sum_recenter_bound

end RieszChaos.ProofsB
