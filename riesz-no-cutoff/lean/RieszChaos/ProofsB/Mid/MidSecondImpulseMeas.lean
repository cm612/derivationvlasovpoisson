module
public import RieszChaos.ProofsB.Mid.MidActualSecondImpulse
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
/-- Actual second-mark velocity derivative of the weighted impulse,
jointly measurable in both marks. -/
theorem mid_second_impulse_joint_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s L c B ν : ℝ} (hs : s∈Icc 0 T)
    (hL : 0<L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1) :
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s q.1 (q.2.1,a)) q.2.2) := by
  have hD := mid_raw_derivative_clamped_measurable hα hframe hχ hs hL.le hL1 hc hcB hν
  let τ := volume.restrict (Ioc (0:ℝ) L)
  have hmap : Measurable (fun q : (Phase×Phase)×ℝ=>(q.2,q.1.2,q.1.1)) :=
    measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst)
  let D (q : (Phase×Phase)×ℝ) := w q.2 • (-fderiv ℝ (fun a : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.2) s (q.1.2.1,a) q.1.1) q.1.2.2)
  have hmD : Measurable D := by
    have H : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun a : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,a) q.2.2) q.2.1.2) ∘ (fun q : (Phase×Phase)×ℝ=>(q.2,q.1.2,q.1.1))) := hD.comp hmap
    exact (hw.comp measurable_snd).smul H.neg
  have hm := (hmD.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
  convert hm using 1
  funext q
  rw [(mid_actual_impulse_second_velocity_derivative hα hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb q.2.1 q.2.2 q.1).fderiv,
    intervalIntegral.integral_of_le hL.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  unfold D
  simp only [clamp01_eq_of_mem_Ioc hu]
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
  rw [(mid_centered_second_velocity_derivative hα hframe hχ hs' ht hc hcB hν q.1 q.2.1 q.2.2).fderiv]
end RieszChaos.ProofsB
