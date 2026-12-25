module

public import RieszChaos.ProofsB.Mid.MidRawDerivativeMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Measurability of centering a time-dependent vector kernel on
one fixed phase law. Parameter order time/first mark/second mark is
retained; this avoids re-elaborating actual CLM derivatives during
the parameter integral. -/
theorem mid_measurable_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Phase) [SigmaFinite μ] (D : ℝ→Phase→Phase→E)
    (hD : Measurable (fun q : ℝ×Phase×Phase=>D q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ×Phase×Phase=>D q.1 q.2.1 q.2.2-(∫ y,D q.1 q.2.1 y ∂μ)) := by
  have hm : Measurable (fun q : (ℝ×Phase)×Phase=>(q.1.1,q.1.2,q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hDm : Measurable (fun q : (ℝ×Phase)×Phase=>D q.1.1 q.1.2 q.2) :=
    hD.comp hm
  have hMean : Measurable (fun q : ℝ×Phase=>∫ y,D q.1 q.2 y ∂μ) :=
    hDm.stronglyMeasurable.integral_prod_right'.measurable
  have hmap : Measurable (fun q : ℝ×Phase×Phase=>(q.1,q.2.1)) := measurable_fst.prodMk measurable_snd.fst
  exact hD.sub (hMean.comp hmap)

end RieszChaos.ProofsB
