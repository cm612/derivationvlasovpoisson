module

public import RieszChaos.Proofs.KernelAdjoint

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory RieszChaos.Proofs
open scoped ENNReal

/-- Composition of operators with Schur kernels is represented by the kernel convolution. -/
theorem varSup_rep_comp {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K L : Phase → Phase → ℝ} {A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hK : IsSchurKernel μ K) (hL : IsSchurKernel μ L)
    (hA : RepresentsIntegralOperator K A) (hB : RepresentsIntegralOperator L B) :
    RepresentsIntegralOperator (fun x z => ∫ y, K x y * L y z ∂μ) (A * B) := by
  intro f
  obtain ⟨CK,hCK⟩ := hK.column
  obtain ⟨CL,hCL⟩ := hL.column
  let G (p : Phase × Phase) := L p.1 p.2 * (f : Phase → ℝ) p.2
  let F (p : Phase × Phase × Phase) := K p.1 p.2.1 * G p.2
  let u (y : Phase) := ∫⁻ z, ‖G (y,z)‖ₑ ∂μ
  have hf := (Lp.aestronglyMeasurable f)
  have hfi : Integrable (f : Phase → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  have hG : AEStronglyMeasurable G (μ.prod μ) := hL.measurable.aestronglyMeasurable.mul hf.comp_snd
  have hu : AEMeasurable u μ := hG.eNorm.lintegral_prod_right'
  have hF : AEStronglyMeasurable F (μ.prod (μ.prod μ)) :=
    (hK.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).aestronglyMeasurable.mul hG.comp_snd
  have hgFin : (∫⁻ p, ‖G p‖ₑ ∂μ.prod μ) < ⊤ := by
    simp only [G, eNorm_mul]
    exact (op_schur_col hL.measurable CL hCL _ hf.eNorm).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hfi.2)
  have huFin : (∫⁻ y, u y ∂μ) < ⊤ :=
    (lintegral_prod _ hG.eNorm).symm.trans_lt hgFin
  have hFi : Integrable F (μ.prod (μ.prod μ)) := by
    refine ⟨hF, ?_⟩
    change (∫⁻ p, ‖F p‖ₑ ∂μ.prod (μ.prod μ)) < ⊤
    calc
      _ = ∫⁻ x, ∫⁻ p : Phase × Phase, ‖K x p.1‖ₑ * ‖G p‖ₑ ∂μ.prod μ ∂μ := by
        simpa only [F, eNorm_mul] using lintegral_prod (fun p => ‖F p‖ₑ) hF.eNorm
      _ = ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * u y ∂μ ∂μ := by
        apply lintegral_congr
        intro x
        have hm : Measurable (fun p : Phase × Phase => ‖K x p.1‖ₑ) :=
          (hK.measurable.comp (measurable_const.prodMk measurable_fst)).eNorm
        have hMx : AEMeasurable (fun p : Phase × Phase => ‖K x p.1‖ₑ * ‖G p‖ₑ) (μ.prod μ) :=
          hm.aemeasurable.mul hG.eNorm
        rw [lintegral_prod _ hMx]
        apply lintegral_congr
        intro y
        exact lintegral_const_mul' ‖K x y‖ₑ (fun z => ‖G (y,z)‖ₑ) eNorm_ne_top
      _ = ∫⁻ p : Phase × Phase, ‖K p.1 p.2‖ₑ * u p.2 ∂μ.prod μ :=
        (lintegral_prod _ (hK.measurable.eNorm.aemeasurable.mul hu.comp_snd)).symm
      _ ≤ CK * ∫⁻ y, u y ∂μ := op_schur_col hK.measurable CK hCK _ hu
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top huFin
  filter_upwards [hA (B f), hFi.prod_right_ae] with x hx hix
  change (A (B f) : Phase → ℝ) x = _
  rw [hx]
  calc
    _ = ∫ y, ∫ z, K x y * G (y,z) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hB f] with y hy
      rw [hy]
      exact (integral_const_mul _ _).symm
    _ = ∫ z, ∫ y, K x y * G (y,z) ∂μ ∂μ := integral_integral_swap hix
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y => (mul_assoc (K x y) (L y z) (f z)).symm)

end RieszChaos.ProofsB
