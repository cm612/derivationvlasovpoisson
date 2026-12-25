module

public import RieszChaos.ProofsB.Mid.MidDifferentiateMean
public import RieszChaos.ProofsB.Mid.MidRawDerivativeUniform
public import RieszChaos.ProofsB.Mid.MidRawVelocityDiff
public import RieszChaos.ProofsB.Mid.MidRawDerivativeFixedMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 550000

/-- First-mark derivative of actual N2 centeredKernel is exactly
the centered derivative of actual rawKernel, under the same
launch law. The crude cutoff supremum is used only for
differentiation under the integral, never the analytic row rate. -/
theorem mid_actual_centered_derivative {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s u c B ν : ℝ}
    (hs : s∈Icc 0 T) (hu : 0≤u) (hu1 : u≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (x v : Pos) (z : Phase) :
    HasFDerivAt (fun w : Pos=>centredKernel α f χ B c ν Φ (s+u) s (x,w) z)
      (fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (x,w) z) v-
        ∫ y,fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (x,w) y) v ∂(vlasovMeasure f s)) v := by
  obtain ⟨C,hC,H⟩ := mid_raw_derivative_uniform hα hbase hframe hχ
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let F (w : Pos) (y : Phase) := rawKernel α χ B c ν Φ (s+u) s (x,w) y
  have hFm (w : Pos) : Measurable (F w) := by
    have Hm := measurable_rawKernel_fixed hframe ht hs' hχ (hc.trans_le hcB) hc hν
    have hm : Measurable (fun y : Phase=>((x,w),y)) := measurable_const.prodMk measurable_id
    have Hm' : Measurable (fun q : Phase×Phase=>rawKernel α χ B c ν Φ (s+u) s q.1 q.2) := Hm
    have H'' : Measurable ((fun q : Phase×Phase=>rawKernel α χ B c ν Φ (s+u) s q.1 q.2) ∘ (fun y : Phase=>((x,w),y))) :=
      Hm'.comp hm
    exact H''
  have hFb (w : Pos) (y : Phase) : ‖F w y‖≤c^(-α) :=
    norm_rawKernel_le_cpow (by linarith) hχ (hc.trans_le hcB) hc hν hcB Φ (s+u) s (x,w) y
  have hDiff (w : Pos) (y : Phase) : DifferentiableAt ℝ (fun a=>F a y) w :=
    mid_raw_velocity_differentiable hα hframe hχ hs' ht hc hcB hν x y w
  have hm := mid_raw_derivative_clamped_measurable hα hframe hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
  have hDm (w : Pos) : Measurable (fun y=>fderiv ℝ (fun a=>F a y) w) := by
    have hp : Measurable (fun y : Phase=>(u,(x,w),y)) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have Hm : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+clamp01 1 q.1) s (q.2.1.1,v) q.2.2) q.2.1.2) ∘ (fun y : Phase=>(u,(x,w),y))) := hm.comp hp
    change Measurable (fun y : Phase=>fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+clamp01 1 u) s (x,v) y) w) at Hm
    have he : clamp01 1 u=u := by unfold clamp01; rw [min_eq_left hu1,max_eq_right hu]
    rwa [he] at Hm
  have hDb (w : Pos) (y : Phase) : ‖fderiv ℝ (fun a=>F a y) w‖≤C*(c^(-(1+α))+ν⁻¹*c^(-α)) :=
    H s hs' u hu hu1 ht.2 c B ν hc hcB hν x w y
  have HH := mid_centered_fderiv (μ:=μ) F hFm hFb hDiff hDm hDb v z
  exact HH

end RieszChaos.ProofsB
