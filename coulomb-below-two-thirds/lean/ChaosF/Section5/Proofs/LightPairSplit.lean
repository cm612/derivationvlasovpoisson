module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightMeanBias
public import ChaosF.Section5.Proofs.LightFarImpulse

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- The receiving map is a continuous linear map (the existing
IsRecv bound is unchanged). -/
noncomputable def lightRecvMap {CM : ℝ} {M : Phase→Phase→Phase} (hM : IsRecv CM M) (z : Phase) :
    Phase→L[ℝ]Phase := (IsLinearMap.mk' (M z) (hM.linear z)).toContinuousLinearMap

theorem light_recv_apply {CM : ℝ} {M : Phase→Phase→Phase} (hM : IsRecv CM M) (z x : Phase) :
    lightRecvMap hM z x=M z x := rfl

/-- Exact split of endImp into uncentred full near and exterior
impulses and the field term, before applying the receiving map. -/
theorem light_pair_split {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T)
    (hε : 0<E.ε N) (back : Bool) (z z' : Phase) :
    endImp I E back z z'=
      lightNearRaw χ E I back z z'+
      (lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back z z'-lightMeanImpulse E I back z) := by
  let s := I.from' back
  let t := I.to' back
  let Kn := radialForce χ (E.K N) I.h
  let Kf := outForce χ E.ζ (E.ε N) (4*I.h)
  let F := fun (K : Pos→Pos) u=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b z').1)
  let G := fun u=>((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b z).1
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  have hIcc : uIcc s t=Icc I.a I.b := by cases back <;> simp [s,t,Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hW : Icc I.a I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out ha hb hu
  have hX (w : Phase) : ContinuousOn (fun u=>(E.φ u I.b w).1) (Icc I.a I.b) :=
    fun u hu=>((hE.flow.deriv I.b hb u (hW hu) w).continuousAt.fst).continuousWithinAt
  have hF (K : Pos→Pos) (hK : Continuous K) : ContinuousOn (F K) (uIcc s t) := by
    rw [hIcc]
    exact ((hK.comp_continuousOn ((hX z).sub (hX z'))).const_smul (charge N))
  have hK := pointwise_core_cont hE.cut hε
  have hKn : Continuous Kn := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hG : ContinuousOn G (uIcc s t) := by
    let k := fun u=>max (min s t) (min u (max s t))
    have hsc : s∈paddedWindow E.T pad := by cases back <;> simp [s,Step.from',ha,hb]
    have htc : t∈paddedWindow E.T pad := by cases back <;> simp [t,Step.to',ha,hb]
    have he := (ib_E_cont hE.data hE.flow hb hsc htc z).const_smul (((N:ℝ)-1)⁻¹)
    apply he.continuousOn.congr
    intro u hu
    change G u=((N:ℝ)-1)⁻¹ • ChaosF.E E.f (k u) (E.φ (k u) I.b z).1
    unfold G k
    rw [ib_clamp_id hu]
  have hKf (x : Pos) : Kf x=E.K N x-Kn x := by
    unfold Kf Kn outForce Env.K
    rw [show 4*I.h/4=I.h by ring]
  have hFf : F Kf=fun u=>F (E.K N) u-F Kn u := by
    funext u
    unfold F
    rw [hKf,smul_sub]
  change impulseVec I.h s t (fun u=>F (E.K N) u-G u)=impulseVec I.h s t (F Kn)+(impulseVec I.h s t (F Kf)-impulseVec I.h s t G)
  rw [pointwise_impulse_sub _ _ _ _ _ (hF (E.K N) hK) hG,hFf,pointwise_impulse_sub _ _ _ _ _ (hF (E.K N) hK) (hF Kn hKn)]
  abel

/-- Exterior and compact-plus-tail kernels have the exact same
reference impulse and the same conditional mean. -/
theorem light_far_pair_split {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T)
    (hε : 0<E.ε N) (back : Bool) (z z' : Phase) :
    lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back z z'=
      lightKernelImpulse (lightCompactKernel χ (E.K N) I.h) E I back z z'+
      lightKernelImpulse (outForce χ E.ζ (E.ε N) 4) E I back z z' := by
  let s := I.from' back
  let t := I.to' back
  let K₁ := outForce χ E.ζ (E.ε N) (4*I.h)
  let K₂ := outForce χ E.ζ (E.ε N) 4
  let F := fun (K : Pos→Pos) u=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b z').1)
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  have hIcc : uIcc s t=Icc I.a I.b := by cases back <;> simp [s,t,Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hW : Icc I.a I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out ha hb hu
  have hX (w : Phase) : ContinuousOn (fun u=>(E.φ u I.b w).1) (Icc I.a I.b) :=
    fun u hu=>((hE.flow.deriv I.b hb u (hW hu) w).continuousAt.fst).continuousWithinAt
  have hF (K : Pos→Pos) (hK : Continuous K) : ContinuousOn (F K) (uIcc s t) := by
    rw [hIcc]
    exact ((hK.comp_continuousOn ((hX z).sub (hX z'))).const_smul (charge N))
  have hK := pointwise_core_cont hE.cut hε
  have hOut (r : ℝ) : Continuous (outForce χ E.ζ (E.ε N) r) :=
    hK.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK)
  have hsplit : F (lightCompactKernel χ (E.K N) I.h)=fun u=>F K₁ u-F K₂ u := by
    funext u
    unfold F lightCompactKernel K₁ K₂ outForce Env.K
    rw [show 4*I.h/4=I.h by ring,show (4:ℝ)/4=1 by norm_num,←smul_sub]
    congr 1
    abel
  change impulseVec I.h s t (F K₁)=impulseVec I.h s t (F (lightCompactKernel χ (E.K N) I.h))+impulseVec I.h s t (F K₂)
  rw [hsplit,pointwise_impulse_sub _ _ _ _ _ (hF K₁ (hOut _)) (hF K₂ (hOut _))]
  abel

/-- The uncentred full impulse is exactly the sum of the two
uncentred pieces used in the light-row test. -/
theorem light_full_raw_split {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T)
    (hε : 0<E.ε N) (back : Bool) (z z' : Phase) :
    lightKernelImpulse (E.K N) E I back z z'=
      lightNearRaw χ E I back z z'+lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back z z' := by
  let s := I.from' back
  let t := I.to' back
  let Kn := radialForce χ (E.K N) I.h
  let Kf := outForce χ E.ζ (E.ε N) (4*I.h)
  let F := fun (K : Pos→Pos) u=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b z').1)
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  have hIcc : uIcc s t=Icc I.a I.b := by cases back <;> simp [s,t,Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hW : Icc I.a I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out ha hb hu
  have hX (w : Phase) : ContinuousOn (fun u=>(E.φ u I.b w).1) (Icc I.a I.b) :=
    fun u hu=>((hE.flow.deriv I.b hb u (hW hu) w).continuousAt.fst).continuousWithinAt
  have hF (K : Pos→Pos) (hK : Continuous K) : ContinuousOn (F K) (uIcc s t) := by
    rw [hIcc]
    exact ((hK.comp_continuousOn ((hX z).sub (hX z'))).const_smul (charge N))
  have hK := pointwise_core_cont hE.cut hε
  have hKn : Continuous Kn := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hFf : F Kf=fun u=>F (E.K N) u-F Kn u := by
    funext u
    unfold F Kf Kn outForce Env.K
    rw [show 4*I.h/4=I.h by ring,smul_sub]
  change impulseVec I.h s t (F (E.K N))=impulseVec I.h s t (F Kn)+impulseVec I.h s t (F Kf)
  rw [hFf,pointwise_impulse_sub _ _ _ _ _ (hF (E.K N) hK) (hF Kn hKn)]
  abel

/-- Bounded continuous kernel impulses are integrable under the
terminal reference probability measure. -/
theorem light_kernel_impulse_integrable {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h) (hpad : I.h<pad)
    (K : Pos→Pos) (hK : Continuous K) (B : ℝ) (hB : 0≤B) (hcap : ∀ x,‖K x‖≤B)
    (back : Bool) (z : Phase) :
    Integrable (lightKernelImpulse K E I back z) (RepulsiveChaos.markLaw E.f I.b) := by
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  let μ := RepulsiveChaos.markLaw E.f I.b
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hb).1
  exact (integrable_const (charge N*I.h*B)).mono'
    ((light_kernel_impulse_meas hE I ht K hK back).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (light_kernel_impulse_cap hE I ht hh hpad K hK B hB hcap back z))

/-- Receiving-map transfer of a centred row, preserving its exact
source list and reference mean. -/
theorem light_received_centered_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (J : Finset ι) (w : ι→Ω) (F U V : Ω→Phase)
    (hF : F=fun z=>U z+V z) (hiU : Integrable U μ) (hiV : Integrable V μ)
    (L : Phase→L[ℝ] Phase) (C : ℝ) (hL : ∀ z,‖L z‖≤C*‖z‖) (hC : 0≤C) :
    ‖∑ j∈J,(L (F (w j))-∫ z,L (F z) ∂μ)‖≤
      C*(‖∑ j∈J,(U (w j)-∫ z,U z ∂μ)‖+‖∑ j∈J,(V (w j)-∫ z,V z ∂μ)‖) := by
  have hiF : Integrable F μ := hF ▸ hiU.add hiV
  simp_rw [L.integral_comp_comm hiF,←map_sub,←map_sum]
  refine (hL _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [hF,integral_add hiU hiV]
  have he : (∑ j∈J,(U (w j)+V (w j)-((∫ z,U z ∂μ)+(∫ z,V z ∂μ))))=
      (∑ j∈J,(U (w j)-∫ z,U z ∂μ))+(∑ j∈J,(V (w j)-∫ z,V z ∂μ)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    abel
  rw [he]
  exact norm_add_le _ _

end ChaosF.Proofs
