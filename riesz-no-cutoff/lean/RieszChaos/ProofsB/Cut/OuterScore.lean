module

public import RieszChaos.ProofsB.Cut.OuterOrdinary
public import RieszChaos.ProofsB.Cut.OuterTarget
public import RieszChaos.ProofsB.Cut.OuterFinish

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_outer_score (D : CutTrial) (hD : cut_is_score D) (ha : D.α ≤ maxSubcriticalAlpha)
    (hl : cut_outer_last_at D) : cut_sub_independent_input D := by
  apply cut_outer_finish D _ hl
  apply cut_outer_ordinary D hD ha
  unfold maxSubcriticalAlpha at ha
  exact cut_outer_target D.hα (by linarith) hD.1.toBaseProfile D.hχ D.frame
    (by norm_num) (by linarith) (by norm_num)

end RieszChaos.ProofsB
