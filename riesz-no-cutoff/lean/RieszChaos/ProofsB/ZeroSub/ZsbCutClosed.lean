module

public import RieszChaos.ProofsB.SignCore.CutMicroClosed
public import RieszChaos.ProofsB.ZeroSub.ZsbClose

/-! # The inputs of `cor:zero` from the open inputs of `lem:micro`

Kept apart from `CutMicroClosed`, because the objects of `cor:zero` import the statement of `lem:micro`. -/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

/-- The two estimates for the mixtures which `cor:zero` needs. -/
theorem cut_zero_closed (hT : ∀ D : CutTrial, cut_transport_at D) : ZsbCutCoulomb ∧ ZsbCutSubcritical :=
  ⟨(cut_micro_mixture_closed hT).1, (cut_micro_mixture_closed hT).2⟩

end RieszChaos.ProofsB
