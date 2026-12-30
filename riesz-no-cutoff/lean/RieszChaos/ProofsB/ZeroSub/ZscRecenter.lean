module

public import RieszChaos.ProofsB.ZeroSub.ZscPairMoment

/-! # Centering bounded tensor approximants in each row -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

noncomputable def zsc_recenter (μ : Measure Phase) (g : Phase → ℝ) (z : Phase) : ℝ :=
  g z - ∫ x, g x ∂μ

theorem zsc_recenter_mean (μ : Measure Phase) [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg : Integrable g μ) :
    (∫ z, zsc_recenter μ g z ∂μ) = 0 := by
  rw [show zsc_recenter μ g = fun z => g z - ∫ x, g x ∂μ from rfl,
    integral_sub hg (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem zsc_recenter_tensor (μ : Measure Phase) [IsProbabilityMeasure μ]
    {g h : Phase → ℝ} (hg : Integrable g μ) (hh : Integrable h μ) :
    IsSeparatelyCentred μ (fun z w => zsc_recenter μ g z * zsc_recenter μ h w) := by
  constructor <;> intro z
  · rw [integral_const_mul, zsc_recenter_mean μ hh, mul_zero]
  · rw [integral_mul_const, zsc_recenter_mean μ hg, zero_mul]

/-- Uniform estimate for the difference of a product of centered coordinates
and the same product computed with the limiting centering. -/
theorem zsc_recenter_tensor_bound (μ : Measure Phase)
    {g h : Phase → ℝ} {A B a b : ℝ} (hA : ∀ z, |g z| ≤ A)
    (hB : ∀ z, |h z| ≤ B)
    (ha : |∫ z, g z ∂μ| ≤ a) (hb : |∫ z, h z ∂μ| ≤ b) (z w : Phase) :
    |zsc_recenter μ g z * zsc_recenter μ h w - g z * h w| ≤ A*b + B*a + a*b := by
  have ha0 := (abs_nonneg _).trans ha
  have hB0 := (abs_nonneg _).trans (hB w)
  have hb0 := (abs_nonneg _).trans hb
  let x := ∫ z, g z ∂μ
  let y := ∫ z, h z ∂μ
  have heq : zsc_recenter μ g z * zsc_recenter μ h w - g z * h w =
      -(g z * y) - (h w * x) + x*y := by
    unfold zsc_recenter x y
    ring
  rw [heq]
  calc
    _ ≤ |-(g z * y) - h w * x| + |x*y| := abs_add_le _ _
    _ ≤ |g z * y| + |h w * x| + |x*y| := by
      refine add_le_add ?_ le_rfl
      simpa only [abs_neg, sub_eq_add_neg] using abs_add_le (-(g z * y)) (-(h w * x))
    _ ≤ A*b + B*a + a*b := by
      simp only [abs_mul]
      exact add_le_add (add_le_add
        (mul_le_mul (hA z) hb (abs_nonneg _) ((abs_nonneg _).trans (hA z)))
        (mul_le_mul (hB w) ha (abs_nonneg _) hB0))
        (mul_le_mul ha hb (abs_nonneg _) ha0)

#print axioms zsc_recenter_mean
#print axioms zsc_recenter_tensor
#print axioms zsc_recenter_tensor_bound

end RieszChaos.ProofsB
