module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusCenter
public import RieszChaos.ProofsB.Mid.MidImpulseVelocityDiff

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval

set_option maxHeartbeats 680000 in
theorem cut_mix_centered_time_measurable {α T : ℝ} {f g : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hframe : IsVlasovFrame α T g Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s L B c ν : ℝ} (hs : s∈Icc 0 T)
    (hL : 0≤L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    Measurable (fun q : ℝ×Phase×Phase=>centredKernel α f χ B c ν Φ (s+clamp01 L q.1) s q.2.1 q.2.2) := by
  let R (q : (ℝ×Phase)×Phase) := rawKernel α χ B c ν Φ (s+clamp01 L q.1.1) s q.1.2 q.2
  have hf := continuous_flow_clamped hframe hs hL hL1
  have h1 : Continuous (fun q : (ℝ×Phase)×Phase=>Φ (s+clamp01 L q.1.1) s q.1.2) :=
    hf.comp (continuous_fst.fst.prodMk continuous_fst.snd)
  have h2 : Continuous (fun q : (ℝ×Phase)×Phase=>Φ (s+clamp01 L q.1.1) s q.2) :=
    hf.comp (continuous_fst.fst.prodMk continuous_snd)
  have hR : Continuous R := by
    have H := (mid_annulus_raw_continuous hα hχ hc hcB hν).comp (h1.prodMk h2)
    convert H using 1
    funext q
    rfl
  have hM : Measurable (fun q : ℝ×Phase=>∫ w,R (q,w) ∂(vlasovMeasure f s)) :=
    hR.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hRawMap : Measurable (fun q : ℝ×Phase×Phase=>((q.1,q.2.1),q.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hMeanMap : Measurable (fun q : ℝ×Phase×Phase=>(q.1,q.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hRm : Measurable (fun q : ℝ×Phase×Phase=>R ((q.1,q.2.1),q.2.2)) := hR.measurable.comp hRawMap
  have hMm : Measurable (fun q : ℝ×Phase×Phase=>∫ w,R ((q.1,q.2.1),w) ∂(vlasovMeasure f s)) := hM.comp hMeanMap
  change Measurable (fun q : ℝ×Phase×Phase=>R ((q.1,q.2.1),q.2.2)-(∫ w,R ((q.1,q.2.1),w) ∂(vlasovMeasure f s)))
  exact hRm.sub hMm

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 720000 in
theorem cut_mix_impulse_velocity_derivative (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) {N : ℕ} (hN : 1 ≤ N) {s L c B ν : ℝ} (hs : s∈Icc 0 V.T)
    (hL : 0<L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1)
    (x v : Pos) (z : Phase) :
    HasFDerivAt (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (x,a) z)
      (∫ u in (0:ℝ)..L,w u • fderiv ℝ (fun a : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (x,a) z) v) v := by
  obtain ⟨C,hC,HC⟩ := cut_mix_raw_derivative_uniform V hm
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure (V.F N) s
  haveI : IsProbabilityMeasure μ := V.prob N hN s hs'
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let t (u : ℝ) := clamp01 L u
  let F (a : Pos) (u : ℝ) := w (t u) • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s (x,a) z
  let D (a : Pos) (u : ℝ) := fderiv ℝ (fun b : Pos=>F b u) a
  have ht (u : ℝ) : t u∈Icc 0 L := clamp01_mem hL.le u
  have ht1 (u : ℝ) : t u≤1 := (ht u).2.trans hL1
  have ht' (u : ℝ) : s+t u∈profileTimeInterval V.T := ⟨by linarith [hs.1,(ht u).1],by linarith [hs.2,ht1 u]⟩
  have hw' : Measurable (fun u=>w (t u)) := hw.comp (continuous_clamp01 L).measurable
  have hmeasure := cut_mix_centered_time_measurable (f := V.F N) V.hα.one_lt V.frame V.hχ hs hL.le hL1 hc hcB hν
  have hFm (a : Pos) : Measurable (F a) := by
    have hmap : Measurable (fun u : ℝ=>(u,((x,a),z))) := measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ=>((x,a),z)))
    have Hm0 : Measurable ((fun q : ℝ×Phase×Phase=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+clamp01 L q.1) s q.2.1 q.2.2) ∘ (fun u : ℝ=>(u,((x,a),z)))) := hmeasure.comp hmap
    have Hm : Measurable (fun u : ℝ=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s (x,a) z) := Hm0
    exact hw'.smul Hm
  have hFb (a : Pos) (u : ℝ) : ‖F a u‖≤2*c^(-V.α) := by
    unfold F
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb (t u) (ht u))).trans ?_
    have hb := norm_rawKernel_le_cpow V.hα.pos V.hχ (hc.trans_le hcB) hc hν hcB V.flow.Φ (s+t u) s
    have hmean : ‖centring V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s (x,a)‖ ≤ c^(-V.α) :=
      (norm_integral_le_integral_norm _).trans (by
        simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ (fun _ => norm_nonneg _))
          (integrable_const _) (ae_of_all _ (hb (x,a))))
    exact (norm_sub_le _ _).trans ((add_le_add (hb (x,a) z) hmean).trans_eq (by ring))
  have hDiff (a : Pos) (u : ℝ) : DifferentiableAt ℝ (fun b=>F b u) a := by
    change DifferentiableAt ℝ (w (t u) • (fun b : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s (x,b) z)) a
    exact ((cut_mix_centered_derivative V hm hN hs (ht u).1 (ht1 u) hc hcB hν x a z).const_smul (w (t u))).differentiableAt
  let M := C*(c^(-(1+V.α))+ν⁻¹*c^(-V.α))
  have hM : 0≤M := by unfold M; positivity
  have hRawDb (a : Pos) (u : ℝ) (y : Phase) :
      ‖fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) y) a‖≤M :=
    HC s hs (t u) (ht u).1 (ht1 u) c B ν hc hcB hν x a y
  have hcentD (a : Pos) (u : ℝ) := (cut_mix_centered_derivative V hm hN hs (ht u).1 (ht1 u) hc hcB hν x a z).fderiv
  have hD_eq (a : Pos) (u : ℝ) :
      D a u=w (t u) • (fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) z) a-
        (∫ y,fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) y) a ∂μ)) := by
    unfold D F
    have H := ((cut_mix_centered_derivative V hm hN hs (ht u).1 (ht1 u) hc hcB hν x a z).const_smul (w (t u))).fderiv
    exact H
  let U (t : ℝ) (p z : Phase) := fderiv ℝ
    (fun v : Pos => rawKernel V.α V.χ B c ν V.flow.Φ (s+clamp01 L t) s (p.1,v) z) p.2
  have hU : Measurable (fun q : ℝ×Phase×Phase => U q.1 q.2.1 q.2.2) :=
    mid_raw_derivative_clamped_measurable V.hα.one_lt V.frame V.hχ hs hL.le hL1 hc hcB hν
  have hmD := mid_measurable_center μ U hU
  have hDm (a : Pos) : Measurable (D a) := by
    have hmap : Measurable (fun u : ℝ=>(u,((x,a),z))) := measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ=>((x,a),z)))
    have Hm0 : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+clamp01 L q.1) s (q.2.1.1,b) q.2.2) q.2.1.2-
        ∫ y,fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+clamp01 L q.1) s (q.2.1.1,b) y) q.2.1.2 ∂μ) ∘ (fun u : ℝ=>(u,((x,a),z)))) := hmD.comp hmap
    have Hm : Measurable (fun u : ℝ=>fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) z) a-
        ∫ y,fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) y) a ∂μ) := Hm0
    have Hm' := hw'.smul Hm
    rw [show D a=(fun u=>w (t u) • (fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) z) a-
        ∫ y,fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) y) a ∂μ)) from funext (hD_eq a)]
    exact Hm'
  have hDb (a : Pos) (u : ℝ) : ‖D a u‖≤2*M := by
    rw [hD_eq,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb (t u) (ht u))).trans ?_
    have hI : (∫ y,‖fderiv ℝ (fun b : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+t u) s (x,b) y) a‖ ∂μ)≤M := by
      have H := integral_mono_of_nonneg (μ:=μ) (ae_of_all _ (fun _=>norm_nonneg _)) (integrable_const M) (ae_of_all _ (hRawDb a u))
      simpa using H
    exact (norm_sub_le _ _).trans ((add_le_add (hRawDb a u z) ((norm_integral_le_integral_norm _).trans hI)).trans_eq (by ring))
  have H := mid_differentiate_mean (μ:=τ) F hFm hFb hDiff hDm hDb v
  have hF_eq (a : Pos) : (∫ u,F a u ∂τ)=∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (x,a) z := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have he : t u=u := clamp01_eq_of_mem_Ioc hu
    change w (t u) • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+t u) s (x,a) z=w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (x,a) z
    rw [he]
  have hD_int : (∫ u,D v u ∂τ)=∫ u in (0:ℝ)..L,w u • fderiv ℝ (fun a : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (x,a) z) v := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have he : t u=u := clamp01_eq_of_mem_Ioc hu
    rw [hD_eq,←hcentD v u,he]
  have H' : HasFDerivAt (fun a=>∫ u,F a u ∂τ) (∫ u,D v u ∂τ) v := H
  rw [show (fun a=>∫ u,F a u ∂τ)=(fun a=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (x,a) z) from funext hF_eq,hD_int] at H'
  exact H'

end RieszChaos.ProofsB
