module

public import RieszChaos.ProofsB.VariantSub.WeightedVariantKernel
public import RieszChaos.ProofsB.IndependentFlowSupport
public import CoulombCutoff.Infra.VP.LocalFlow

/-! # The true transported limit solves the physical variant equation -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped NNReal

set_option maxHeartbeats 1000000 in
theorem variant_classical_of_transport {T R A α ρ : ℝ} {χ : ℝ  →  ℝ}
    (hT : 0<T) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hα₂ : α ≤ 2) (hρ : 0 ≤ ρ)
    {g : Phase  →  ℝ} (hg : ContDiff ℝ 1 g) (hgi : Integrable g) (hgp : ∀ z,0<g z)
    {f : ℝ  →  Phase  →  ℝ} {φ : ℝ  →  ℝ  →  Phase  →  Phase}
    (hφ : IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ f)) φ)
    (hTr : ∀ t ∈ fixedTimeInterval T,∀ z,f t z=g (φ 0 t z))
    (hA' : ∀ t ∈ fixedTimeInterval T,∀ z,‖f t z‖ ≤ A*(japaneseBracket z^10)⁻¹)
    (hEc : Continuous (fun q : ℝ×Pos=>variantRieszField α ρ χ f q.1 q.2))
    (hEd : ∀ t,Differentiable ℝ (variantRieszField α ρ χ f t))
    (hEDc : Continuous (fun q : ℝ×Pos=>fderiv ℝ (variantRieszField α ρ χ f q.1) q.2))
    (hED : ∀ t x,‖fderiv ℝ (variantRieszField α ρ χ f t) x‖ ≤ R) :
    f 0=g ∧ IsVariantClassicalVlasovOn α ρ χ T f ∧
      (∀ t ∈ fixedTimeInterval T,∀ z,0<f t z) ∧
      ∀ t ∈ fixedTimeInterval T,(∫ z,f t z)=∫ z,g z := by
  let E := variantRieszField α ρ χ f
  let F := CoulombCutoff.vlasovField E
  let K : NNReal := ⟨R,hR⟩
  have hFc : Continuous (Function.uncurry F) := continuous_uncurry_vlasovField hEc
  have hFd (t : ℝ) : Differentiable ℝ (F t) := fun z=>
    (CoulombCutoff.hasFDerivAt_vlasovField (G:=E) (hEd t z.1).hasFDerivAt).differentiableAt
  have hFDc := continuous_fderiv_vlasovField hEd hEDc
  have hFbound (t : ℝ) (z : Phase) : ‖fderiv ℝ (F t) z‖ ≤ (⟨1+R,by positivity⟩ : NNReal) :=
    (CoulombCutoff.norm_fderiv_vlasovField_le (G:=E) (hEd t) z).trans (add_le_add le_rfl (hED t z.1))
  have hEL (t : ℝ) : LipschitzWith K (E t) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hEd t)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    exact hED t x
  have H := hasFDerivAt_timedepFlow_initial hFc hFd hFDc hFbound hφ 0
  let s := fixedTimeInterval T ×ˢ (univ : Set Phase)
  let u (q : ℝ×Phase) := g (φ 0 q.1 q.2)
  have hu : ContDiff ℝ 1 u := hg.comp H.1
  have hEq : EqOn (fun q : ℝ×Phase=>f q.1 q.2) u s := fun q hq=>hTr q.1 hq.1 q.2
  have hzero : (0:ℝ) ∈ fixedTimeInterval T := ⟨le_rfl,hT.le⟩
  have hMP (t : ℝ) : MeasurePreserving (φ 0 t) volume volume :=
    vlasovFlow_measurePreserving hEc hEL hφ 0 t
  have hMass (t : ℝ) (ht : t ∈ fixedTimeInterval T) : (∫ z,f t z)=∫ z,g z := by
    rw [show f t = g ∘ φ 0 t from funext (hTr t ht)]
    exact (integral_map_of_stronglyMeasurable (μ:=volume) (hMP t).measurable
      hg.continuous.stronglyMeasurable).symm.trans
      (congrArg (fun μ : Measure Phase=>∫ z,g z ∂μ) (hMP t).map_eq)
  have hfi (t : ℝ) (ht : t ∈ fixedTimeInterval T) : Integrable (f t) := by
    rw [show f t=g ∘ φ 0 t from funext (hTr t ht)]
    exact (hMP t).integrable_comp_of_integrable hgi
  have hfc (t : ℝ) (ht : t ∈ fixedTimeInterval T) : Continuous (f t) := by
    rw [show f t=g ∘ φ 0 t from funext (hTr t ht)]
    exact hu.continuous.comp (continuous_const.prodMk continuous_id)
  let I := ∫ v : Pos,w1PosWeight v
  have hI : 0 ≤ I := integral_nonneg w1_pos_weight_nonneg
  have hSlice' (t : ℝ) (ht : t ∈ fixedTimeInterval T) (x v : Pos) :
      ‖f t (x,v)‖ ≤ (256*A*w1PosWeight x)*w1PosWeight v :=
    (hA' t ht (x,v)).trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hA).trans_eq (by ring))
  have hSlice (t : ℝ) (ht : t ∈ fixedTimeInterval T) (x : Pos) : Integrable (fun v : Pos=>f t (x,v)) :=
    (w1_pos_weight_integrable.const_mul _).mono'
      (((hfc t ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (hSlice' t ht x))
  have hDens (t : ℝ) (ht : t ∈ fixedTimeInterval T) (x : Pos) :
      ‖spatialDensity f t x‖ ≤ 256*A*I*w1PosWeight x :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _=>norm_nonneg _) (w1_pos_weight_integrable.const_mul _)
      (ae_of_all _ (hSlice' t ht x))).trans_eq (by rw [integral_const_mul]; dsimp [I]; ring))
  have hDc (t : ℝ) (ht : t ∈ fixedTimeInterval T) : Continuous (spatialDensity f t) := by
    apply continuous_of_dominated (bound:=fun v=>256*A*w1PosWeight v)
    · exact fun x=>((hfc t ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro x
      exact ae_of_all _ fun v=>(hSlice' t ht x v).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (w1_pos_weight_le_one _))
          (w1_pos_weight_nonneg _))
    · exact w1_pos_weight_integrable.const_mul _
    · exact ae_of_all _ fun v=>(hfc t ht).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC,hK⟩ := variant_weighted_kernel_integral
  obtain ⟨hKm,hKB⟩ := hK hχ hα hα₂ hρ
  refine ⟨funext (fun z=>(hTr 0 hzero z).trans (congrArg g (hφ.self 0 z))),
    ⟨hu.contDiffOn.congr hEq,hfi,hSlice,?_,?_⟩,
    fun t ht z=>(hTr t ht z).symm ▸ hgp _,hMass⟩
  · intro t ht x
    have H' : Integrable (fun y : Pos=>spatialDensity f t (x-y) • variantKernel α ρ χ y) :=
      ((hKB x).1.const_mul (256*A*I)).mono'
        (((hDc t ht).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hKm.aestronglyMeasurable)
        (ae_of_all _ fun y=>by
          change ‖spatialDensity f t (x-y) • variantKernel α ρ χ y‖ ≤ _
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right (hDens t ht (x-y)) (norm_nonneg _)).trans_eq (by ring))
    simpa only [Function.comp_def,sub_sub_cancel] using H'.comp_sub_left x
  · intro t ht z
    have hts : (t,z) ∈ s := ⟨ht,mem_univ _⟩
    have hUniq : UniqueDiffWithinAt ℝ s (t,z) :=
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) _ hts
    have hDu := hg.differentiable one_ne_zero (φ 0 t z) |>.hasFDerivAt.comp (t,z) (H.2 t z)
    change fderivWithin ℝ _ s (t,z) (1,F t z)=0
    rw [fderivWithin_congr hEq (hEq hts)]
    change HasFDerivAt u _ (t,z) at hDu
    rw [hDu.hasFDerivWithinAt.fderivWithin hUniq,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply]
    simp

end RieszChaos.ProofsB
