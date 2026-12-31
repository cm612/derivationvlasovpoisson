module

public import RieszChaos.ProofsB.M3.DriftEnvelope

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Adding a uniformly bounded correction costs its supremum in either
first row norm of a probability law. -/
theorem cut_mark_add_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F G : X → ℝ} {A B : ℝ}
    (hG : ∀ x, 0 ≤ G x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdom : ∀ x, F x ≤ G x+B)
    (hrow : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal A) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (A+B) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (G x+B) ∂μ :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hdom x)
    _ = (∫⁻ x, ENNReal.ofReal (G x) ∂μ) + ENNReal.ofReal B := by
      simp_rw [fun x => ENNReal.ofReal_add (hG x) hB]
      rw [lintegral_add_right _ measurable_const,lintegral_const]
      simp
    _ ≤ _ := by
      rw [ENNReal.ofReal_add hA hB]
      exact add_le_add hrow le_rfl

/-- A force-weighted row needs only the absolute first moment of the
fixed force weight for the added one-mark term. -/
theorem cut_mark_add_weighted {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G K : X → ℝ} {A B W : ℝ}
    (hG : ∀ x, 0 ≤ G x) (hK : ∀ x, 0 ≤ K x) (hKm : Measurable K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hdom : ∀ x, F x ≤ G x+B)
    (hrow : (∫⁻ x, ENNReal.ofReal (G x*K x) ∂μ) ≤ ENNReal.ofReal A)
    (hforce : (∫⁻ x, ENNReal.ofReal (K x) ∂μ) ≤ ENNReal.ofReal W) :
    (∫⁻ x, ENNReal.ofReal (F x*K x) ∂μ) ≤ ENNReal.ofReal (A+B*W) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (G x*K x + B*K x) ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hdom x) (hK x)
    _ = (∫⁻ x, ENNReal.ofReal (G x*K x) ∂μ) +
        ENNReal.ofReal B*(∫⁻ x, ENNReal.ofReal (K x) ∂μ) := by
      simp_rw [fun x => ENNReal.ofReal_add (mul_nonneg (hG x) (hK x)) (mul_nonneg hB (hK x))]
      rw [lintegral_add_right _ (hKm.const_mul B).ennreal_ofReal]
      simp_rw [ENNReal.ofReal_mul hB]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add hA (mul_nonneg hB hW),ENNReal.ofReal_mul hB]
      gcongr

/-- A second row norm also absorbs the supremum of the added term.
The factor two leaves the shell powers unchanged. -/
theorem cut_mark_add_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F G : X → ℝ} {A B : ℝ}
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGi : Integrable (fun x => G x^2) μ)
    (hdom : ∀ x, F x ≤ G x+B) (hrow : (∫ x, G x^2 ∂μ) ≤ A^2) :
    (∫ x, F x^2 ∂μ) ≤ (2*(A+B))^2 := by
  have hb : ∀ x, F x^2 ≤ 2*G x^2+2*B^2 := fun x =>
    (pow_le_pow_left₀ (hF x) (hdom x) 2).trans (by nlinarith [sq_nonneg (G x-B)])
  calc
    _ ≤ ∫ x, 2*G x^2+2*B^2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((hGi.const_mul 2).add (integrable_const _)) (ae_of_all _ hb)
    _ = 2*(∫ x, G x^2 ∂μ)+2*B^2 := by
      calc
        _ = (∫ x, 2*G x^2 ∂μ)+(∫ _ : X, 2*B^2 ∂μ) :=
          integral_add (hGi.const_mul 2) (integrable_const _)
        _ = _ := by rw [integral_const_mul,integral_const]; simp
    _ ≤ _ := by nlinarith only [hrow,mul_nonneg hA hB,sq_nonneg A,sq_nonneg B]

/-- An ordinary first row norm is stable under the same pointwise bound. -/
theorem cut_mark_add_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F G : X → ℝ} {A B : ℝ}
    (hF : ∀ x, 0 ≤ F x) (hGi : Integrable G μ)
    (hdom : ∀ x, F x ≤ G x+B) (hrow : (∫ x, G x ∂μ) ≤ A) :
    (∫ x, F x ∂μ) ≤ A+B := by
  calc
    _ ≤ ∫ x, G x+B ∂μ := integral_mono_of_nonneg (ae_of_all _ hF)
      (hGi.add (integrable_const _)) (ae_of_all _ hdom)
    _ = (∫ x, G x ∂μ)+B := by
      calc
        _ = (∫ x, G x ∂μ)+(∫ _ : X, B ∂μ) := integral_add hGi (integrable_const _)
        _ = _ := by rw [integral_const]; simp
    _ ≤ _ := by linarith only [hrow]

end RieszChaos.ProofsB
