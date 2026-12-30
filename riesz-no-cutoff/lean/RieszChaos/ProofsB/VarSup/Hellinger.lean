module

public import RieszChaos.Information.PosteriorMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

private theorem sqrt_sub_abs_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).2
  rw [sq_abs]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have h := mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, h]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have h := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, h]

/-- Affinity against a probability density has a square-root modulus in the
integrated absolute distance between the reference densities. -/
theorem varSup_hellinger {X : Type} [MeasurableSpace X] (μ : Measure X)
    (p q r : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 ≤ r x)
    (hip : Integrable p μ) (hiq : Integrable q μ) (hir : Integrable r μ)
    (hpm : ∫ x, p x ∂μ = 1) :
    |(∫ x, Real.sqrt (p x * q x) ∂μ) - (∫ x, Real.sqrt (p x * r x) ∂μ)| ≤
      Real.sqrt (∫ x, |q x - r x| ∂μ) := by
  have hLp (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hif : Integrable f μ) :
      MemLp (fun x => Real.sqrt (f x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hif.aestronglyMeasurable)).2 ?_
    simpa only [Real.sq_sqrt (hf _)] using hif
  have hpLp := hLp p hp hip
  have hAff (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hif : Integrable f μ) :
      Integrable (fun x => Real.sqrt (p x * f x)) μ := by
    have hm : Integrable (fun x => Real.sqrt (p x) * Real.sqrt (f x)) μ :=
      hpLp.integrable_mul (hLp f hf hif)
    simpa only [Real.sqrt_mul (hp _)] using hm
  have hqInt := hAff q hq hiq
  have hrInt := hAff r hr hir
  have hAbsLp := hLp (fun x => |q x - r x|) (fun x => abs_nonneg _) (hiq.sub hir).abs
  have hConj : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hConj
    (ae_of_all μ fun x => Real.sqrt_nonneg (p x))
    (ae_of_all μ fun x => Real.sqrt_nonneg |q x - r x|)
    (by simpa using hpLp) (by simpa using hAbsLp)
  rw [← integral_sub hqInt hrInt]
  calc
    _ ≤ ∫ x, |Real.sqrt (p x * q x) - Real.sqrt (p x * r x)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, Real.sqrt (p x) * Real.sqrt |q x - r x| ∂μ := by
      refine integral_mono (hqInt.sub hrInt).abs (hpLp.integrable_mul hAbsLp) fun x => ?_
      rw [Real.sqrt_mul (hp x), Real.sqrt_mul (hp x), ← mul_sub, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg (p x))]
      exact mul_le_mul_of_nonneg_left (sqrt_sub_abs_le (hq x) (hr x)) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      simpa only [Real.rpow_two, Real.sq_sqrt (hp _), Real.sq_sqrt (abs_nonneg _),
        hpm, ← Real.sqrt_eq_rpow, Real.sqrt_one, one_mul] using hCS

end RieszChaos.ProofsB
