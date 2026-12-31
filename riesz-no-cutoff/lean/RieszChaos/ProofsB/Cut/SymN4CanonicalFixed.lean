module

public import RieszChaos.ProofsB.Cut.SymShiftFixed
public import RieszChaos.ProofsB.Cut.SymRegPrimitiveRows

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos MeasureTheory

set_option maxHeartbeats 420000 in
theorem cut_sym_fixed_all (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) :
    cut_sym_fixed D R := by
  intro N r l s hr hl hl1 hs p g μ
  let _ : IsProbabilityMeasure μ :=
    h.base.isProbabilityMeasure_vlasovMeasure h.frame (profileTimeInterval_subset hs)
  obtain ⟨⟨B,hB,hp⟩,hc⟩ := cut_sym_p_fixed D R h N hr hl hl1 hs
  refine ⟨hp.diff,hp.meas,hp.grad,hc,hp.bounded,?_,cut_sym_drift_center D R h N hr hl hs⟩
  intro i
  obtain ⟨P,hP,_,hg⟩ := hp.bounded
  have hI : Integrable (g i) μ :=
    (integrable_const P).mono' (hp.grad.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hg i))
  apply ContinuousLinearMap.ext
  intro a
  rw [ContinuousLinearMap.integral_apply hI]
  exact hp.center i a

end RieszChaos.ProofsB
