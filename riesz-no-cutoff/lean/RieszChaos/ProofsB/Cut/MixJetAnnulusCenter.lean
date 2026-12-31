module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusDerivative
public import RieszChaos.ProofsB.Mid.MidActualCenteredRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set

set_option maxHeartbeats 650000 in
theorem cut_mix_centered_derivative (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N) {s u c B ν : ℝ}
    (hs : s∈Icc 0 D.T) (hu : 0≤u) (hu1 : u≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (x v : Pos) (z : Phase) :
    HasFDerivAt (fun w : Pos=>centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s (x,w) z)
      (fderiv ℝ (fun w : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s (x,w) z) v-
        ∫ y,fderiv ℝ (fun w : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s (x,w) y) v ∂(vlasovMeasure (D.F N) s)) v := by
  obtain ⟨C,hC,H⟩ := cut_mix_raw_derivative_uniform D hm
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u∈profileTimeInterval D.T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let μ := vlasovMeasure (D.F N) s
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  let F (w : Pos) (y : Phase) := rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s (x,w) y
  have hFm (w : Pos) : Measurable (F w) := by
    have Hm := measurable_rawKernel_fixed D.frame ht hs' D.hχ (hc.trans_le hcB) hc hν
    have hm : Measurable (fun y : Phase=>((x,w),y)) := measurable_const.prodMk measurable_id
    have Hm' : Measurable (fun q : Phase×Phase=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s q.1 q.2) := Hm
    have H'' : Measurable ((fun q : Phase×Phase=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s q.1 q.2) ∘ (fun y : Phase=>((x,w),y))) :=
      Hm'.comp hm
    exact H''
  have hFb (w : Pos) (y : Phase) : ‖F w y‖≤c^(-D.α) :=
    norm_rawKernel_le_cpow (by linarith [D.hα.one_lt]) D.hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ (s+u) s (x,w) y
  have hDiff (w : Pos) (y : Phase) : DifferentiableAt ℝ (fun a=>F a y) w :=
    mid_raw_velocity_differentiable D.hα.one_lt D.frame D.hχ hs' ht hc hcB hν x y w
  have hmeasure := mid_raw_derivative_clamped_measurable D.hα.one_lt D.frame D.hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
  have hDm (w : Pos) : Measurable (fun y=>fderiv ℝ (fun a=>F a y) w) := by
    have hp : Measurable (fun y : Phase=>(u,(x,w),y)) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have Hm : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun v : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+clamp01 1 q.1) s (q.2.1.1,v) q.2.2) q.2.1.2) ∘ (fun y : Phase=>(u,(x,w),y))) := hmeasure.comp hp
    change Measurable (fun y : Phase=>fderiv ℝ (fun v : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+clamp01 1 u) s (x,v) y) w) at Hm
    have he : clamp01 1 u=u := by unfold clamp01; rw [min_eq_left hu1,max_eq_right hu]
    rwa [he] at Hm
  have hDb (w : Pos) (y : Phase) : ‖fderiv ℝ (fun a=>F a y) w‖≤C*(c^(-(1+D.α))+ν⁻¹*c^(-D.α)) :=
    H s hs u hu hu1 c B ν hc hcB hν x w y
  have HH := mid_centered_fderiv (μ:=μ) F hFm hFb hDiff hDm hDb v z
  exact HH

set_option maxHeartbeats 650000 in
theorem cut_mix_centered_derivative_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ,1≤N → ∀ s∈Icc 0 D.T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤1→0<ν→0≤d→d≤2-D.α→∀ p : Phase,
      let F := midCenteredDerivNorm D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s
      let μ := vlasovMeasure (D.F N) s
      Integrable (F p) μ ∧ Integrable (fun z=>F z p) μ ∧
      (∫ z,F p z ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) ∧
      (∫ z,F z p ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) := by
  obtain ⟨C,hC,HR⟩ := cut_mix_raw_derivative_rows D hm hα2
  obtain ⟨Csup,hCsup,HS⟩ := cut_mix_raw_derivative_uniform D hm
  refine ⟨2*C,by positivity,?_⟩
  intro N hN s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα p F μ
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u∈profileTimeInterval D.T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  let Q (p z : Phase) := fderiv ℝ (fun w : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s (p.1,w) z) p.2
  let M := C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d))
  let M' := Csup*(c^(-(1+D.α))+ν⁻¹*c^(-D.α))
  have hM : 0≤M := by unfold M; positivity
  have hM' : 0≤M' := by unfold M'; positivity
  have hmeasure := mid_raw_derivative_clamped_measurable D.hα.one_lt D.frame D.hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
  have hp : Measurable (fun q : Phase×Phase=>(u,q)) := (measurable_const : Measurable (fun _ : Phase×Phase=>u)).prodMk measurable_id
  have hDm : Measurable (Function.uncurry Q) := by
    have Hm : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun v : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+clamp01 1 q.1) s (q.2.1.1,v) q.2.2) q.2.1.2) ∘ (fun q : Phase×Phase=>(u,q))) := hmeasure.comp hp
    have he : clamp01 1 u=u := by unfold clamp01; rw [min_eq_left hu1,max_eq_right hu]
    change Measurable (fun q : Phase×Phase=>fderiv ℝ (fun w : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+clamp01 1 u) s (q.1.1,w) q.2) q.1.2) at Hm
    rwa [he] at Hm
  have hDb (x y : Phase) : ‖Q x y‖≤M' := HS s hs u hu hu1 c B ν hc hcB hν x.1 x.2 y
  have hRow (x : Phase) : ∫ y,‖Q x y‖ ∂μ≤M := (HR N hN s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα x).2.2.1
  have hCol (y : Phase) : ∫ x,‖Q x y‖ ∂μ≤M := (HR N hN s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα y).2.2.2
  obtain ⟨hR,hC'⟩ := mid_center_derivative_rows Q hDm hM' hM hDb hRow hCol
  have he (x y : Phase) : F x y=‖Q x y-(∫ w,Q x w ∂μ)‖ := by
    have H := (cut_mix_centered_derivative D hm hN hs hu hu1 hc hcB hν x.1 x.2 y).fderiv
    exact congrArg norm H
  have hR' := hR p
  have hC'' := hC' p
  rw [show F p=(fun y=>‖Q p y-(∫ w,Q p w ∂μ)‖) from funext (he p)]
  simp_rw [he]
  refine ⟨hR'.1,hC''.1,hR'.2.trans_eq ?_,hC''.2.trans_eq ?_⟩ <;> unfold M <;> ring

end RieszChaos.ProofsB
