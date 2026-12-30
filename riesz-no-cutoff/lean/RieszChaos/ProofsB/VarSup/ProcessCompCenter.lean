module

public import RieszChaos.ProofsB.VarSup.Uniform
public import RieszChaos.Estimates.BackwardDefs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- The symmetrized composition of a bounded symmetric centred kernel with a
centred kernel with uniform row and column bounds is separately centred. -/
theorem varSup_process_comp_center {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ} {M : ℝ≥0∞}
    (hp : Measurable (Function.uncurry P))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |P x y| ≤ C)
    (hs : ∀ x y, P x y = P y x) (hQ : VarSupUniform μ Q M)
    (hpc : IsSeparatelyCentred μ P) (hqc : IsSeparatelyCentred μ Q) :
    IsSeparatelyCentred μ (fun x y =>
      kernelComposition μ P Q x y + kernelComposition μ (transposedKernel Q) P x y) := by
  obtain ⟨C, hC, hPb⟩ := hb
  let K := kernelComposition μ P Q
  have hiQ : Integrable (Function.uncurry Q) (μ.prod μ) := by
    refine ⟨hQ.meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hQ.meas.eNorm.aemeasurable]
    exact (lintegral_mono hQ.row).trans_lt (by simpa using hQ.fin)
  have hQcol (y : Phase) : Integrable (fun x => Q x y) μ :=
    ⟨hQ.meas.of_uncurry_right.aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ((hQ.col y).trans_lt hQ.fin)⟩
  have hrow (x : Phase) : Integrable (K x) μ ∧ (∫ y, K x y ∂μ) = 0 := by
    let F (p : Phase × Phase) := P x p.1 * Q p.1 p.2
    have hm : Measurable F := (hp.of_uncurry_left.comp measurable_fst).mul hQ.meas
    have hi : Integrable F (μ.prod μ) := by
      refine (hiQ.norm.const_mul C).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      change ‖P x p.1 * Q p.1 p.2‖ ≤ C * ‖Q p.1 p.2‖
      rw [norm_mul, Real.norm_eq_abs (P x p.1)]
      exact mul_le_mul_of_nonneg_right (hPb x p.1) (norm_nonneg _)
    refine ⟨hi.integral_prod_right, ?_⟩
    calc
      (∫ y, K x y ∂μ) = ∫ p, F p ∂μ.prod μ := (integral_prod_symm F hi).symm
      _ = ∫ w, ∫ y, P x w * Q w y ∂μ ∂μ := integral_prod F hi
      _ = 0 := by simp_rw [integral_const_mul, hqc.1, mul_zero, integral_zero]
  have hcol (y : Phase) : Integrable (fun x => K x y) μ ∧ (∫ x, K x y ∂μ) = 0 := by
    let F (p : Phase × Phase) := P p.1 p.2 * Q p.2 y
    have hm : Measurable F := hp.mul (hQ.meas.of_uncurry_right.comp measurable_snd)
    have hi : Integrable F (μ.prod μ) := by
      refine (((hQcol y).comp_snd μ).norm.const_mul C).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      change ‖P p.1 p.2 * Q p.2 y‖ ≤ C * ‖Q p.2 y‖
      rw [norm_mul, Real.norm_eq_abs (P p.1 p.2)]
      exact mul_le_mul_of_nonneg_right (hPb p.1 p.2) (norm_nonneg _)
    refine ⟨hi.integral_prod_left, ?_⟩
    calc
      (∫ x, K x y ∂μ) = ∫ p, F p ∂μ.prod μ := (integral_prod F hi).symm
      _ = ∫ w, ∫ x, P x w * Q w y ∂μ ∂μ := integral_prod_symm F hi
      _ = 0 := by simp_rw [integral_mul_const, hpc.2, zero_mul, integral_zero]
  have hflip (x y : Phase) : kernelComposition μ (transposedKernel Q) P x y = K y x := by
    unfold K kernelComposition transposedKernel
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    change Q w x * P w y = P y w * Q w x
    rw [hs w y, mul_comm]
  simp_rw [hflip]
  constructor
  · intro x
    rw [integral_add (hrow x).1 (hcol x).1, (hrow x).2, (hcol x).2, add_zero]
  · intro y
    rw [integral_add (hcol y).1 (hrow y).1, (hcol y).2, (hrow y).2, add_zero]

end RieszChaos.ProofsB
