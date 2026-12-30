module

public import RieszChaos.ProofsB.Mid.MidRawVelocityDerivative
public import RieszChaos.ProofsB.Mid.MidImpulseLip
public import RieszChaos.ProofsB.N2.N2TimePair
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

/-- Joint measurability of the derivative of the actual raw
annulus at clamped times. The parameter is (time, position, second
mark), and the differentiating coordinate is the first velocity.
The existing measurable-parameter fderiv theorem avoids assuming
joint regularity of the derivative. -/
theorem mid_raw_derivative_clamped_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s L B c ν : ℝ} (hs : s∈Icc 0 T)
    (hL : 0≤L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    Measurable (fun q : ℝ×Phase×Phase=>
      fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,v) q.2.2) q.2.1.2) := by
  let F (q : ℝ×Pos×Phase) (v : Pos) := rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1,v) q.2.2
  have hflow := continuous_flow_clamped hframe hs hL hL1
  have h1 : Continuous (fun q : (ℝ×Pos×Phase)×Pos=> Φ (s+clamp01 L q.1.1) s (q.1.2.1,q.2)) :=
    hflow.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))
  have h2 : Continuous (fun q : (ℝ×Pos×Phase)×Pos=> Φ (s+clamp01 L q.1.1) s q.1.2.2) :=
    hflow.comp (continuous_fst.fst.prodMk continuous_fst.snd.snd)
  have h0 := mid_annulus_raw_continuous hα hχ hc hcB hν
  have hcF : Continuous (Function.uncurry F) := by
    have H := h0.comp (h1.prodMk h2)
    convert H using 1
    funext q
    rfl
  have hFm : Measurable (fun q : (ℝ×Pos×Phase)×Pos=>fderiv ℝ (F q.1) q.2) := measurable_fderiv_with_param ℝ hcF
  let m (q : ℝ×Phase×Phase) : (ℝ×Pos×Phase)×Pos := ((q.1,q.2.1.1,q.2.2),q.2.1.2)
  have hm : Measurable m := (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst.snd
  have H : Measurable (fun q : ℝ×Phase×Phase=>fderiv ℝ (F (m q).1) (m q).2) := hFm.comp hm
  change Measurable (fun q : ℝ×Phase×Phase=>fderiv ℝ (F (m q).1) (m q).2)
  exact H

end RieszChaos.ProofsB
