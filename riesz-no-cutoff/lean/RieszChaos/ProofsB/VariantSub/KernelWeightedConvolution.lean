module

public import RieszChaos.ProofsB.VariantSub.KernelLocalConvergence
public import RieszChaos.ProofsB.VariantSub.KernelTailConvergence

/-! # A mixed local-L¹ / exterior-L∞ estimate for the force difference -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory RieszChaos.Proofs

theorem variant_weighted_convolution_error {α ρ B : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (ha₂ : α ≤ 2)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hB : 0 ≤ B)
    (g : Pos→ℝ) (hg : Integrable g) (hgB : ∀ z,‖g z‖ ≤ B) :
    ‖∫ z,g z • (variantKernel α ρ χ z-rieszKernel 2 z)‖ ≤
      B*(∫ z in ball (0:Pos) 1,‖variantKernel α ρ χ z-rieszKernel 2 z‖)
      +(2-α)*∫ z,‖g z‖ := by
  let Δ (z : Pos) := variantKernel α ρ χ z-rieszKernel 2 z
  let A := ball (0:Pos) 1
  have hK : Measurable (fun z=>variantKernel α ρ χ z) := by
    rcases hρ.eq_or_lt with hr|hr
    · simp only [←hr,variantKernel_of_zero_cutoff]
      exact measurable_rieszKernel _
    · simp only [variantKernel_of_pos hr]
      exact ((hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _)
        (fun z=>div_nonneg (norm_nonneg z) hr.le)).measurable.smul (measurable_rieszKernel _))
  have hΔ : Measurable Δ := hK.sub (measurable_rieszKernel 2)
  have ha : IsRieszExponent (2:ℝ) := by norm_num [IsRieszExponent]
  have hPr : IntegrableOn (fun z : Pos=>‖rieszKernel 2 z‖) A :=
    (integrable_indicator_iff measurableSet_ball).1 (pr_q_integrable ha)
  have hNearI : IntegrableOn (fun z=>‖Δ z‖) A := by
    have hh : IntegrableOn (fun z : Pos=>2*‖rieszKernel 2 z‖+1) A :=
      (hPr.const_mul _).add (integrableOn_const measure_ball_lt_top.ne)
    apply hh.mono' hΔ.norm.aestronglyMeasurable
    exact ae_of_all _ fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have h := w1_variant_kernel_dom α ρ χ hχ ⟨hα,ha₂⟩ hρ z
      have hn := norm_sub_le (variantKernel α ρ χ z) (rieszKernel 2 z)
      change ‖variantKernel α ρ χ z-rieszKernel 2 z‖ ≤ _
      linarith
  let H (z : Pos) := ‖g z‖*‖Δ z‖
  have hHm : AEStronglyMeasurable H volume := hg.aestronglyMeasurable.norm.mul hΔ.norm.aestronglyMeasurable
  have hHA : IntegrableOn H A := by
    apply (hNearI.const_mul B).mono' hHm.restrict
    refine ae_of_all _ fun z=>?_ 
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤H z by dsimp [H]; positivity)]
    exact mul_le_mul_of_nonneg_right (hgB z) (norm_nonneg _)
  have hHA' : IntegrableOn H Aᶜ := by
    apply ((hg.norm.mul_const (2-α)).integrableOn (s:=Aᶜ)).mono' hHm.restrict
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball.compl] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤H z by dsimp [H]; positivity)]
    have hfar : 1≤‖z‖ := le_of_not_gt (by simpa [A,mem_ball_zero_iff] using hz)
    exact mul_le_mul_of_nonneg_left (variant_kernel_tail_error hχ hα.le ha₂ hρ hρ' z hfar) (norm_nonneg _)
  have hHI : Integrable H := by
    simpa only [union_compl_self,integrableOn_univ] using hHA.union hHA'
  have h1 : (∫ z in A,H z) ≤ B*∫ z in A,‖Δ z‖ := by
    rw [←integral_const_mul]
    exact setIntegral_mono_on hHA (hNearI.const_mul B) measurableSet_ball
      (fun z _=>mul_le_mul_of_nonneg_right (hgB z) (norm_nonneg _))
  have h2 : (∫ z in Aᶜ,H z) ≤ (2-α)*∫ z,‖g z‖ := by
    calc
      _ ≤ ∫ z in Aᶜ,(2-α)*‖g z‖ :=
        setIntegral_mono_on hHA' ((hg.norm.const_mul _).integrableOn) measurableSet_ball.compl
          (fun z hz=>by
            have hfar : 1≤‖z‖ := le_of_not_gt (by simpa [A,mem_ball_zero_iff] using hz)
            rw [mul_comm (2-α)]
            exact mul_le_mul_of_nonneg_left (variant_kernel_tail_error hχ hα.le ha₂ hρ hρ' z hfar) (norm_nonneg _))
      _ ≤ ∫ z,(2-α)*‖g z‖ := integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun z=>mul_nonneg (sub_nonneg.mpr ha₂) (norm_nonneg _)) (hg.norm.const_mul _)
      _ = _ := integral_const_mul _ _
  change ‖∫ z,g z • Δ z‖ ≤ _
  calc
    _ ≤ ∫ z,H z := by simpa only [H,norm_smul,Real.norm_eq_abs,←Real.norm_eq_abs]
      using norm_integral_le_integral_norm (fun z=>g z • Δ z)
    _ = (∫ z in A,H z)+(∫ z in Aᶜ,H z) := (integral_add_compl measurableSet_ball hHI).symm
    _ ≤ _ := add_le_add h1 h2

end RieszChaos.ProofsB
