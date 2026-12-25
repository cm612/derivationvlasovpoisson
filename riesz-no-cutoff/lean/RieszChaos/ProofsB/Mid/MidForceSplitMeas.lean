module

public import RieszChaos.ProofsB.Mid.MidForceSplitRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Both actual centered physical force splits are jointly measurable
in the two labels at each launch time and cutoff. -/
theorem mid_force_split_measurable (α e : ℝ) (μ : Measure Phase) [SigmaFinite μ] :
    Measurable (Function.uncurry (midInnerForce α e μ)) ∧
    Measurable (Function.uncurry (midOuterForce α e μ)) := by
  let K (q : Phase×Phase) := rieszKernel α (position q.1-position q.2)
  have hmK : Measurable K := (pr_rieszKernel_measurable α).comp (measurable_fst.fst.sub measurable_snd.fst)
  let I (q : Phase×Phase) := ind_Kin α e (position q.1-position q.2)
  let O (q : Phase×Phase) := ind_Kout α e (position q.1-position q.2)
  have hmI : Measurable I := by
    unfold I ind_Kin
    exact hmK.ite (measurableSet_le (measurable_fst.fst.sub measurable_snd.fst).norm measurable_const) measurable_const
  have hmO : Measurable O := hmK.sub hmI
  have hMeanI : Measurable (fun i=>∫ j,I (i,j) ∂μ) := hmI.stronglyMeasurable.integral_prod_right'.measurable
  have hMeanO : Measurable (fun i=>∫ j,O (i,j) ∂μ) := hmO.stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨hmI.sub (hMeanI.comp measurable_fst),hmO.sub (hMeanO.comp measurable_fst)⟩

end RieszChaos.ProofsB
