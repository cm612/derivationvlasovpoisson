module
public import RieszChaos.ProofsB.InfoData.VariantPhaseField
public import RieszChaos.ProofsB.InfoData.VariantFirstClass
public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight
public import CoulombCutoff.Infra.VP.LocalIteration

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff NNReal Topology

/-- A weighted continuous density has all integrability needed for
the actual variant Vlasov operator, uniformly at fixed time. -/
theorem w1_variant_weighted_integrability (α ρ : ℝ) (χ : ℝ→ℝ)
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (f : Phase→ℝ) (hf : Continuous f) (A : ℝ) (hA : 0≤A)
    (hb : ∀ z,‖f z‖≤A*w1PhaseWeight z) :
    Integrable f ∧ (∀ x : Pos,Integrable (fun v : Pos=>f (x,v))) ∧
    ∀ x : Pos,Integrable (fun y : Pos=>(∫ v : Pos,f (y,v)) • variantKernel α ρ χ (x-y)) := by
  have hw (z : Phase) : w1PhaseWeight z≤(Real.pi^3/6)*fixedW z := by
    have h1 : 1≤japaneseBracket z := (le_max_left _ _).trans (w1_jb_norm_comparison z).1
    have hp : 0<japaneseBracket z := japaneseBracket_pos _
    unfold w1PhaseWeight fixedW
    have he : Real.pi^3/6*(6/Real.pi^3/(japaneseBracket z)^8)=(japaneseBracket z^8)⁻¹ := by
      field_simp [Real.pi_ne_zero,hp.ne']
    rw [he]
    exact inv_anti₀ (pow_pos hp _) (pow_le_pow_right₀ h1 (by norm_num))
  have hfi : Integrable f := (fixedW_integrable.const_mul (A*(Real.pi^3/6))).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun z=>(hb z).trans
      ((mul_le_mul_of_nonneg_left (hw z) hA).trans_eq (by ring)))
  let D := 256*(∫ v : Pos,w1PosWeight v)
  have hD : 0≤D := mul_nonneg (by norm_num) (integral_nonneg w1_pos_weight_nonneg)
  have hs (x : Pos) : Integrable (fun v : Pos=>f (x,v)) ∧
      ‖∫ v : Pos,f (x,v)‖≤D*A*w1PosWeight x := by
    have H (v : Pos) : ‖f (x,v)‖≤256*A*w1PosWeight x*w1PosWeight v :=
      (hb _).trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hA).trans_eq (by ring))
    have hi : Integrable (fun v : Pos=>f (x,v)) := (w1_pos_weight_integrable.const_mul _).mono'
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ H)
    refine ⟨hi,?_⟩
    calc
      _≤∫ v : Pos,‖f (x,v)‖ := norm_integral_le_integral_norm _
      _≤∫ v : Pos,256*A*w1PosWeight x*w1PosWeight v :=
        integral_mono hi.norm (w1_pos_weight_integrable.const_mul _) H
      _=_ := by rw [integral_const_mul]; unfold D; ring
  obtain ⟨K,hK,H⟩ := w1_variant_weighted_kernel_integral
  have hm : Measurable (fun y : Pos=>∫ v : Pos,f (y,v)) :=
    (hf.measurable.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  refine ⟨hfi,fun x=>(hs x).1,?_⟩
  intro x
  have hshift : Integrable (fun y : Pos=>‖variantKernel α ρ χ (x-y)‖*w1PosWeight y) := by
    have H' := ((H α ρ χ hχ hα hρ x).1).comp_sub_left x
    simpa only [Function.comp_apply,sub_sub_cancel] using H'
  apply (hshift.const_mul (D*A)).mono'
    (hm.smul ((w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ).comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
  exact ae_of_all _ fun y=>by
    change ‖(∫ v : Pos,f (y,v)) • variantKernel α ρ χ (x-y)‖≤_
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hs y).2 (norm_nonneg _)).trans_eq (by ring)

/-- Classical equation for the actual variant flow limit. Joint C¹
is obtained from the time-continuous spatial field Jacobian, not
from a derivative of the singular kernel. -/
theorem w1_variant_classical_from_flow {α ρ T δ : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hT : 0<T) (hTδ : T<δ)
    (fin : Phase→ℝ) (hfin : ContDiff ℝ 1 fin)
    (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase)
    (hfix : ∀ t z,f t z=fin (φ 0 (clampLE δ t) z))
    (hφ : IsTimeDepFlow (vlasovField (variantRieszField α ρ χ f)) φ)
    (hf : ∀ t,ContDiff ℝ 1 (f t))
    (hc : Continuous (fun p : ℝ×Phase=>f p.1 p.2))
    (hDc : Continuous (fun p : ℝ×Phase=>fderiv ℝ (f p.1) p.2))
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hfb : ∀ t z,‖f t z‖≤A*w1PhaseWeight z)
    (hDb : ∀ t z,‖fderiv ℝ (f t) z‖≤B*w1PhaseWeight z) :
    IsVariantClassicalVlasovOn α ρ χ T f := by
  have hclass : W1VariantFirstClass δ A B f :=
    ⟨fun t=>funext fun z=>by rw [hfix,hfix,clampLE_clampLE],hc,fun t=>(hf t).differentiable one_ne_zero,hDc,hfb,hDb⟩
  obtain ⟨C,hC,H⟩ := w1_variant_first_class_field
  obtain ⟨hEc,hEd,hDE,hEbd,hEK⟩ := H α ρ χ hχ hα hρ δ A B hA hB f hclass
  let E := variantRieszField α ρ χ f
  have hFc : Continuous (Function.uncurry (vlasovField E)) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hEc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFd : ∀ t,Differentiable ℝ (vlasovField E t) := fun t z=>
    (hasFDerivAt_vlasovField ((hEd t) z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous (fun p : ℝ×Phase=>fderiv ℝ (vlasovField E p.1) p.2) := by
    have H : Continuous (fun p : ℝ×Phase=>vlasovLinConst+vlasovLinPart (fderiv ℝ (E p.1) p.2.1)) :=
      continuous_const.add (vlasovLinPart.continuous.comp (hDE.comp (continuous_fst.prodMk continuous_snd.fst)))
    exact H.congr (fun p=>by rw [fderiv_vlasovField_eq (hEd p.1)])
  let K : NNReal := ⟨1+C*B,by positivity⟩
  have hKb : ∀ t z,‖fderiv ℝ (vlasovField E t) z‖≤K := fun t z=>
    (norm_fderiv_vlasovField_le (hEd t) z).trans (add_le_add le_rfl (hEK t z.1))
  obtain ⟨hG1,hGd⟩ := hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0
  have hGc : ContDiff ℝ 1 (fun p : ℝ×Phase=>fin (φ 0 p.1 p.2)) := hfin.comp hG1
  let U := Ioo (-δ) δ×ˢ (univ : Set Phase)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hclamp (t : ℝ) (ht : t∈Ioo (-δ) δ) : clampLE δ t=t := by
    unfold clampLE; rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
  have he : EqOn (fun p : ℝ×Phase=>f p.1 p.2) (fun p=>fin (φ 0 p.1 p.2)) U :=
    fun p hp=>by change f p.1 p.2=fin (φ 0 p.1 p.2); rw [hfix,hclamp p.1 hp.1]
  have hTU : (fixedTimeInterval T×ˢ (univ : Set Phase))⊆U := fun p hp=>
    ⟨⟨by linarith [hp.1.1],hp.1.2.trans_lt hTδ⟩,hp.2⟩
  have HInt (t : ℝ) := w1_variant_weighted_integrability α ρ χ hχ hα hρ (f t) ((hf t).continuous) A hA (hfb t)
  refine ⟨(hGc.contDiffOn.congr he).mono hTU,fun t _=>(HInt t).1,fun t _=>(HInt t).2.1,
    fun t _ x=>(HInt t).2.2 x,?_⟩
  intro t ht z
  have hp : (t,z)∈U := hTU ⟨ht,mem_univ _⟩
  have hd := ((hfin.differentiable one_ne_zero) (φ 0 t z)).hasFDerivAt.comp (t,z) (hGd t z)
  have hEq : (fun p : ℝ×Phase=>f p.1 p.2)=ᶠ[𝓝 (t,z)] (fun p=>fin (φ 0 p.1 p.2)) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) he
  have hfd : HasFDerivAt (fun p : ℝ×Phase=>f p.1 p.2) _ (t,z) :=
    hd.congr_of_eventuallyEq hEq
  change (fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2) (Icc 0 T ×ˢ univ) (t,z)) (1,vlasovField E t z)=0
  rw [hfd.hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ _ ⟨ht,mem_univ _⟩)]
  change ((fderiv ℝ fin (φ 0 t z)).comp (((1 : ℝ→L[ℝ]ℝ).smulRight
    (-(fderiv ℝ (φ 0 t) z) (vlasovField E t z))).coprod (fderiv ℝ (φ 0 t) z))) (1,vlasovField E t z)=0
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coprod_apply,ContinuousLinearMap.smulRight_apply]
  simp

end RieszChaos.ProofsB
