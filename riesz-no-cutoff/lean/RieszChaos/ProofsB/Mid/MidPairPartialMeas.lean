module
public import RieszChaos.ProofsB.Mid.MidRawDerivativeMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Three actual phase partial derivatives of a continuous pair
kernel are measurable, even without continuity of those derivatives.
This uses Mathlib's measurable parameter derivative theorem. -/
theorem mid_pair_partial_meas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : Phase→Phase→E) (hp : Continuous (Function.uncurry p)) :
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun x : Pos=>p (x,q.1.2) q.2) q.1.1) := by
  let F (q : Pos×Phase) (v : Pos) := p (q.1,v) q.2
  let G (q : Phase×Pos) (v : Pos) := p q.1 (q.2,v)
  let H (q : Pos×Phase) (x : Pos) := p (x,q.1) q.2
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (Function.uncurry p ∘ (fun q : (Pos×Phase)×Pos=>((q.1.1,q.2),q.1.2)))
    exact hp.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  have hG : Continuous (Function.uncurry G) := by
    change Continuous (Function.uncurry p ∘ (fun q : (Phase×Pos)×Pos=>(q.1.1,(q.1.2,q.2))))
    exact hp.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hH : Continuous (Function.uncurry H) := by
    change Continuous (Function.uncurry p ∘ (fun q : (Pos×Phase)×Pos=>((q.2,q.1.1),q.1.2)))
    exact hp.comp ((continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd)
  have hmF := measurable_fderiv_with_param ℝ hF
  have hmG := measurable_fderiv_with_param ℝ hG
  have hmH := measurable_fderiv_with_param ℝ hH
  exact ⟨hmF.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd),
    hmG.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd),
    hmH.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)⟩
end RieszChaos.ProofsB
