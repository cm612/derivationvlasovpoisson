module
public import RieszChaos.ProofsB.InfoData.VariantCentring
public import RieszChaos.ProofsB.InfoData.VariantWeightedKernel

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped RealInnerProductSpace

theorem w1_variant_force_weight_integrable {α ρ : ℝ} {χ : ℝ→ℝ} {E : Pos→Pos}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hEm : Measurable E) {C : ℝ} (hC : ∀ x,‖E x‖≤C) (w : Pos) :
    Integrable (fun x : Pos=>‖variantKernel α ρ χ (x-w)-E x‖*(1+‖x‖)^(-(4:ℝ))) := by
  obtain ⟨A,hA,H⟩ := w1_variant_weighted_kernel_integral
  have hI := ((H α ρ χ hχ hα hρ w).1).comp_sub_left w
  have hK : Integrable (fun x : Pos=>‖variantKernel α ρ χ (x-w)‖*w1PosWeight x) := by
    refine hI.congr (Filter.Eventually.of_forall fun x=>?_ )
    change ‖variantKernel α ρ χ (w-x)‖*w1PosWeight (w-(w-x)) = ‖variantKernel α ρ χ (x-w)‖*w1PosWeight x
    rw [sub_sub_cancel,←neg_sub x w,variantKernel_neg,norm_neg]
  have he (x : Pos) : w1PosWeight x=(1+‖x‖)^(-(4:ℝ)) := by
    unfold w1PosWeight
    rw [Real.rpow_neg (by positivity)]
    norm_num
  have hK' : Integrable (fun x : Pos=>‖variantKernel α ρ χ (x-w)‖*(1+‖x‖)^(-(4:ℝ))) := by
    simpa only [he] using hK
  have hv : Integrable (fun x : Pos=>(1+‖x‖)^(-(4:ℝ))) (volume:Measure Pos) :=
    integrable_one_add_norm (μ := (volume:Measure Pos)) (r:=4) (by simp; norm_num)
  apply (hK'.add (hv.const_mul C)).mono'
  · exact ((((w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ).comp (measurable_id.sub_const w)).sub hEm).norm.mul
      ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
  · exact ae_of_all _ fun x=>by
      have hnon : 0≤(1+‖x‖)^(-(4:ℝ)) := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnon)]
      exact (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add le_rfl (hC x))) hnon).trans_eq (by simp only [Pi.add_apply]; ring)

/-- Actual physical linearised force kernel is separately centred,
including its velocity integration by parts for the singular force. -/
theorem w1_variant_kernel_centred {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hf : IsVariantClassicalVlasovOn α ρ χ T f) {t : ℝ} (ht : t∈fixedTimeInterval T)
    (hp : ∀ z,0<f t z) (hcd : ContDiff ℝ 2 (f t)) (hmass : ∫ z,f t z=1)
    {C C1 CE : ℝ} (hC : 0≤C) (hC1 : 0≤C1)
    (hCf : ∀ z,‖f t z‖≤C*japaneseBracket z^(-(8:ℝ)))
    (hCd : ∀ z,‖fderiv ℝ (f t) z‖≤C1*japaneseBracket z^(-(8:ℝ)))
    (hEm : Measurable (variantRieszField α ρ χ f t))
    (hEb : ∀ x,‖variantRieszField α ρ χ f t x‖≤CE) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (w1VariantLinearisedKernel α ρ χ f t) := by
  have hm := hcd.continuous.measurable
  have hp' := fun z=>(hp z).le
  refine ⟨fun z=>?_,fun w=>?_⟩
  · have hi : Integrable (fun w : Phase=>variantKernel α ρ χ (z.1-w.1)-variantRieszField α ρ χ f t z.1)
        (vlasovMeasure f t) := by
      rw [w1_variant_vlasov_integrable hp' hm]
      simp only [smul_sub]
      exact (w1_variant_phase_kernel_integrable hχ hα.1 hρ hf ht hp' hm z.1).sub
        ((hf.integrable t ht).smul_const _)
    unfold w1VariantLinearisedKernel position
    rw [integral_inner hi,w1_variant_linearised_mean_second hχ hα.1 hρ hf ht hp' hm hmass,inner_zero_right]
  · unfold w1VariantLinearisedKernel position
    have hGm : Measurable (fun x : Pos=>variantKernel α ρ χ (x-w.1)-variantRieszField α ρ χ f t x) :=
      ((w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ).comp (measurable_id.sub_const _)).sub hEm
    exact w1_variant_velocity_centring hp hcd C C1 hC hC1 hCf hCd hGm
      (w1_variant_force_weight_integrable hχ hα hρ hEm hEb w.1)

end RieszChaos.ProofsB
