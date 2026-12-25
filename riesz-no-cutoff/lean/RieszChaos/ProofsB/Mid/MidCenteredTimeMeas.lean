module

public import RieszChaos.ProofsB.Mid.MidRawDerivativeMeas
public import RieszChaos.ProofsB.Mid.MidMeasurableCenter

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000

/-- Joint measurability of the physical centered kernel, with the
starting Vlasov law fixed and both marks free. -/
theorem mid_centered_time_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hframe : IsVlasovFrame α T f Φ)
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

/-- Joint measurability of the centered raw derivative under the
fixed launch law. After the differentiation-under-integral identity
this is exactly the actual centered derivative on physical times. -/
theorem mid_centered_raw_derivative_time_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s L B c ν : ℝ} (hs : s∈Icc 0 T)
    (hL : 0≤L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    Measurable (fun q : ℝ×Phase×Phase=>
      (fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,w) q.2.2) q.2.1.2)-
        ∫ y,fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,w) y) q.2.1.2 ∂(vlasovMeasure f s)) := by
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let D (t : ℝ) (p z : Phase) := fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L t) s (p.1,w) z) p.2
  have hD : Measurable (fun q : ℝ×Phase×Phase=>D q.1 q.2.1 q.2.2) :=
    mid_raw_derivative_clamped_measurable hα hframe hχ hs hL hL1 hc hcB hν
  exact mid_measurable_center (vlasovMeasure f s) D hD

end RieszChaos.ProofsB
