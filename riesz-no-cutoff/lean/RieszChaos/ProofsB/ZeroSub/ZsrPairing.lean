module

public import RieszChaos.Estimates.BackwardDefs

/-! # Product weights for regularised backward kernels -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- A product of square-integrable endpoint weights gives a Hilbert–Schmidt
majorant for the backward kernel. -/
theorem zsr_hilbertSchmidtKernel {μ : Measure Phase} [SFinite μ]
    {P : Phase → Phase → ℝ} {w : Phase → ℝ} {C : ℝ}
    (hP : AEStronglyMeasurable (Function.uncurry P) (μ.prod μ))
    (hw : Integrable (fun z => w z ^ 2) μ) (hC : 0 ≤ C) (hw0 : ∀ z, 0 ≤ w z)
    (h : ∀ z z', |P z z'| ≤ C * w z * w z') :
    IsHilbertSchmidtKernel μ P := by
  unfold IsHilbertSchmidtKernel
  apply (memLp_two_iff_integrable_sq hP).2
  have hd : Integrable (fun p : Phase × Phase => C ^ 2 * (w p.1 ^ 2 * w p.2 ^ 2))
      (μ.prod μ) := (hw.mul_prod hw).const_mul _
  refine hd.mono' (hP.pow 2) (ae_of_all _ fun p => ?_)
  change ‖P p.1 p.2 ^ 2‖ ≤ C ^ 2 * (w p.1 ^ 2 * w p.2 ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← mul_pow]
  simpa only [sq_abs, mul_assoc] using
    (sq_le_sq₀ (abs_nonneg (P p.1 p.2))
      (mul_nonneg (mul_nonneg hC (hw0 p.1)) (hw0 p.2))).2 (h p.1 p.2)

/-- A pointwise weighted estimate and a weighted force tail give the
corresponding bound on the backward mean. -/
theorem zsr_kernelPairing_le {μ : Measure Phase} [SFinite μ]
    {P Q : Phase → Phase → ℝ} {w : Phase → ℝ} {A B : ℝ}
    (hPQ : AEStronglyMeasurable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2)
      (μ.prod μ))
    (hQ : Integrable (fun p : Phase × Phase => w p.1 * w p.2 * |Q p.1 p.2|)
      (μ.prod μ))
    (hQt : (∫ p : Phase × Phase, w p.1 * w p.2 * |Q p.1 p.2| ∂μ.prod μ) ≤ B)
    (hA : 0 ≤ A) (hP : ∀ z z', |P z z'| ≤ A * w z * w z') :
    |kernelPairing μ P Q| ≤ A * B := by
  have hdom : ∀ᵐ p : Phase × Phase ∂μ.prod μ,
      ‖P p.1 p.2 * Q p.1 p.2‖ ≤ A * (w p.1 * w p.2 * |Q p.1 p.2|) := by
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hP p.1 p.2) (abs_nonneg _)
  have hI := (hQ.const_mul A).mono' hPQ hdom
  unfold kernelPairing
  rw [← integral_prod _ hI, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ p : Phase × Phase, A * (w p.1 * w p.2 * |Q p.1 p.2|) ∂μ.prod μ :=
      norm_integral_le_of_norm_le (hQ.const_mul A) hdom
    _ ≤ A * B := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hQt hA

end RieszChaos.ProofsB

#print axioms RieszChaos.ProofsB.zsr_hilbertSchmidtKernel

#print axioms RieszChaos.ProofsB.zsr_kernelPairing_le
