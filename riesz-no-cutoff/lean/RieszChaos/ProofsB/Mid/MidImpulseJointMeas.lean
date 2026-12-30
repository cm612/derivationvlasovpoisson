module

public import RieszChaos.ProofsB.Mid.MidActualImpulseRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Joint phase measurability at a fixed launch time of both the
actual centered weighted impulse and its genuine first derivative. -/
theorem mid_impulse_joint_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s L c B ν : ℝ} (hs : s∈Icc 0 T)
    (hL : 0<L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1) :
    Measurable (fun q : Phase×Phase=>∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s q.1 q.2) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s (q.1.1,a) q.2) q.1.2) := by
  have hK := mid_centered_time_measurable hα hframe hχ hs hL.le hL1 hc hcB hν
  have hD := mid_actual_centered_time_derivative_measurable hα hbase hframe hχ hs hL.le hL1 hc hcB hν
  let τ := volume.restrict (Ioc (0:ℝ) L)
  have hmap : Measurable (fun q : (Phase×Phase)×ℝ=>(q.2,q.1)) := measurable_swap
  let K (q : (Phase×Phase)×ℝ) := w q.2 • centredKernel α f χ B c ν Φ (s+clamp01 L q.2) s q.1.1 q.1.2
  let D (q : (Phase×Phase)×ℝ) := w q.2 • fderiv ℝ (fun a : Pos=>centredKernel α f χ B c ν Φ (s+clamp01 L q.2) s (q.1.1.1,a) q.1.2) q.1.1.2
  have hmK : Measurable K := by
    have H : Measurable ((fun q : ℝ×Phase×Phase=>centredKernel α f χ B c ν Φ (s+clamp01 L q.1) s q.2.1 q.2.2) ∘ (fun q : (Phase×Phase)×ℝ=>(q.2,q.1))) := hK.comp hmap
    exact (hw.comp measurable_snd).smul H
  have hmD : Measurable D := by
    have H : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun a : Pos=>centredKernel α f χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,a) q.2.2) q.2.1.2) ∘ (fun q : (Phase×Phase)×ℝ=>(q.2,q.1))) := hD.comp hmap
    exact (hw.comp measurable_snd).smul H
  have hm1 := (hmK.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
  have hm2 := (hmD.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
  constructor
  · convert hm1 using 1
    funext q
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    unfold K
    simp only [clamp01_eq_of_mem_Ioc hu]
  · convert hm2 using 1
    funext q
    rw [(mid_actual_impulse_velocity_derivative hα hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb q.1.1 q.1.2 q.2).fderiv,
      intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    unfold D
    simp only [clamp01_eq_of_mem_Ioc hu]

end RieszChaos.ProofsB
