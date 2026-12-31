module
public import RieszChaos.ProofsB.Mid.MidActualSecondImpulse
public import RieszChaos.ProofsB.Cut.MixJetImpulseDerivativeRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 750000 in
theorem cut_DA_centered_second_velocity_derivative {α T : ℝ} {f g : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hframe : IsVlasovFrame α T g Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s r c B ν : ℝ}
    (hs : s∈profileTimeInterval T) (hr : r∈profileTimeInterval T) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (p : Phase) (x v : Pos) :
    HasFDerivAt (fun w : Pos=>centredKernel α f χ B c ν Φ r s p (x,w))
      (-fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ r s (x,w) p) v) v := by
  have hD := mid_raw_velocity_differentiable hα hframe hχ hs hr hc hcB hν x p v
  have he : (fun w : Pos=>centredKernel α f χ B c ν Φ r s p (x,w))=
      fun w=>-rawKernel α χ B c ν Φ r s (x,w) p-centring α f χ B c ν Φ r s p :=
    funext (fun w=>by unfold centredKernel; rw [mid_raw_kernel_antisymm])
  rw [he]
  exact hD.hasFDerivAt.neg.sub_const _


set_option maxHeartbeats 750000 in
/-- Derivative of the actual weighted centered time impulse in the
second starting velocity, with the negative reversed raw integral. -/
theorem cut_DA_second_impulse_derivative (V : CutTrial)
    (hmix : CutMixture V.α V.T V.g V.flow.Φ V.F) {N : ℕ} (hN : 1 ≤ N)
    {s L c B ν : ℝ} (hs : s∈Icc 0 V.T)
    (hL : 0<L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1)
    (x v : Pos) (z : Phase) :
    HasFDerivAt (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (x,a))
      (∫ u in (0:ℝ)..L,w u • fderiv ℝ (fun a : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (x,a)) v) v := by
  obtain ⟨C,hC,HC⟩ := cut_mix_raw_derivative_uniform V hmix
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure (V.F N) s
  haveI : IsProbabilityMeasure μ := V.prob N hN s hs'
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let t (u : ℝ) := clamp01 L u
  let F (a : Pos) (u : ℝ) := w (t u) • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s z (x,a)
  let D (a : Pos) (u : ℝ) := fderiv ℝ (fun b : Pos=>F b u) a
  have ht (u : ℝ) : t u∈Icc 0 L := clamp01_mem hL.le u
  have ht1 (u : ℝ) : t u≤1 := (ht u).2.trans hL1
  have ht' (u : ℝ) : s+t u∈profileTimeInterval V.T := ⟨by linarith [hs.1,(ht u).1],by linarith [hs.2,ht1 u]⟩
  have hw' : Measurable (fun u=>w (t u)) := hw.comp (continuous_clamp01 L).measurable
  have hm := cut_mix_centered_time_measurable (f := V.F N) V.hα.one_lt V.frame V.hχ hs hL.le hL1 hc hcB hν
  have hFm (a : Pos) : Measurable (F a) := by
    have hmap : Measurable (fun u : ℝ=>(u,(z,(x,a)))) := measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ=>(z,(x,a))))
    have Hm0 : Measurable ((fun q : ℝ×Phase×Phase=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+clamp01 L q.1) s q.2.1 q.2.2) ∘ (fun u : ℝ=>(u,(z,(x,a))))) := hm.comp hmap
    have Hm : Measurable (fun u : ℝ=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s z (x,a)) := Hm0
    exact hw'.smul Hm
  have hFb (a : Pos) (u : ℝ) : ‖F a u‖≤2*c^(-V.α) := by
    unfold F
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb (t u) (ht u))).trans ?_
    have hb := norm_rawKernel_le_cpow V.hα.pos V.hχ (hc.trans_le hcB) hc hν hcB V.flow.Φ (s+t u) s
    have hmean : ‖centring V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s z‖ ≤ c^(-V.α) :=
      (norm_integral_le_integral_norm _).trans (by
        simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ (fun _ => norm_nonneg _))
          (integrable_const _) (ae_of_all _ (hb z)))
    exact (norm_sub_le _ _).trans ((add_le_add (hb z (x,a)) hmean).trans_eq (by ring))
  have hDiff (a : Pos) (u : ℝ) : DifferentiableAt ℝ (fun b=>F b u) a := by
    change DifferentiableAt ℝ (w (t u) • (fun b : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s z (x,b))) a
    exact ((cut_DA_centered_second_velocity_derivative (f := V.F N) V.hα.one_lt V.frame V.hχ hs' (ht' u) hc hcB hν z x a).const_smul (w (t u))).differentiableAt
  let M := C*(c^(-(1+V.α))+ν⁻¹*c^(-V.α))
  have hM : 0≤M := by unfold M; positivity
  have hcentD (a : Pos) (u : ℝ) := (cut_DA_centered_second_velocity_derivative (f := V.F N) V.hα.one_lt V.frame V.hχ hs' (ht' u) hc hcB hν z x a).fderiv
  have hD_eq (a : Pos) (u : ℝ) :
      D a u=w (t u) • (-fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) z) a) := by
    unfold D F
    exact ((cut_DA_centered_second_velocity_derivative (f := V.F N) V.hα.one_lt V.frame V.hχ hs' (ht' u) hc hcB hν z x a).const_smul (w (t u))).fderiv
  have hmD := mid_raw_derivative_clamped_measurable V.hα.one_lt V.frame V.hχ hs hL.le hL1 hc hcB hν
  have hDm (a : Pos) : Measurable (D a) := by
    have hmap : Measurable (fun u : ℝ=>(u,((x,a),z))) := measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ=>((x,a),z)))
    have Hm0 : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+clamp01 L q.1) s (q.2.1.1,b) q.2.2) q.2.1.2) ∘ (fun u : ℝ=>(u,((x,a),z)))) := hmD.comp hmap
    have Hm : Measurable (fun u : ℝ=>fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) z) a) := Hm0
    rw [show D a=(fun u=>w (t u) • (-fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) z) a)) from funext (hD_eq a)]
    exact hw'.smul Hm.neg
  have hDb (a : Pos) (u : ℝ) : ‖D a u‖≤M := by
    rw [hD_eq,norm_smul,Real.norm_eq_abs,norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwb (t u) (ht u))).trans (HC s hs (t u) (ht u).1 (ht1 u) c B ν hc hcB hν x a z)
  have H := mid_differentiate_mean (μ:=τ) F hFm hFb hDiff hDm hDb v
  have hF_eq (a : Pos) : (∫ u,F a u ∂τ)=∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (x,a) := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have he : t u=u := clamp01_eq_of_mem_Ioc hu
    change w (t u) • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s z (x,a)=w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (x,a)
    rw [he]
  have hD_int : (∫ u,D v u ∂τ)=∫ u in (0:ℝ)..L,w u • fderiv ℝ (fun a : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (x,a)) v := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have he : t u=u := clamp01_eq_of_mem_Ioc hu
    rw [hD_eq,←hcentD v u,he]
  have H' : HasFDerivAt (fun a=>∫ u,F a u ∂τ) (∫ u,D v u ∂τ) v := H
  rw [show (fun a=>∫ u,F a u ∂τ)=(fun a=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (x,a)) from funext hF_eq,hD_int] at H'
  exact H'

end RieszChaos.ProofsB
