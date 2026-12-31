module
public import RieszChaos.ProofsB.Cut.OuterMixInner

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped InnerProductSpace

theorem cut_outer_inner_meas {F : Pos → Pos → Pos} (hm : Measurable (Function.uncurry F)) :
    (∀ y : Pos, Measurable (fun x => F x y)) ∧
    (∀ J : Phase → Pos, Measurable J → Measurable (Function.uncurry
      (fun z w : Phase => ⟪J z,F (position z) (position w)⟫_ℝ))) := by
  constructor
  · intro y
    exact hm.comp (show Measurable (fun x : Pos => (x,y)) from measurable_id.prodMk measurable_const)
  · intro J hJ
    have h := hm.comp (show Measurable (fun p : Phase × Phase => (position p.1,position p.2)) from
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    have h' : Measurable (fun p : Phase × Phase => J p.1) := hJ.comp measurable_fst
    exact h'.inner h

end RieszChaos.ProofsB
