module
public import RieszChaos.ProofsB.Mid.MidShiftedPathDerivative
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
/-- The first and second mark velocity partials, and first spatial
partial, of a genuine time/phase derivative within an interval. -/
theorem mid_joint_derivative_partials {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ→Phase→Phase→E) {I : Set ℝ} {s : ℝ} (hs : s∈I) (i j : Phase)
    (J : (ℝ×Phase×Phase)→L[ℝ]E)
    (hJ : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>F q.1 q.2.1 q.2.2) J
        (I ×ˢ (univ : Set (Phase×Phase))) (s,i,j)) :
    (∀ w : Pos,fderiv ℝ (fun v : Pos=>F s (i.1,v) j) i.2 w=J (0,(0,w),0)) ∧
    (∀ w : Pos,fderiv ℝ (fun v : Pos=>F s i (j.1,v)) j.2 w=J (0,0,(0,w))) ∧
    (∀ w : Pos,fderiv ℝ (fun x : Pos=>F s (x,i.2) j) i.1 w=J (0,(w,0),0)) := by
  let V1 : Pos→L[ℝ](ℝ×Phase×Phase) := (ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp
    ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos))
  let V2 : Pos→L[ℝ](ℝ×Phase×Phase) := (ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp
    ((ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos))
  let X1 : Pos→L[ℝ](ℝ×Phase×Phase) := (ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp
    ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos))
  have h1 : HasFDerivAt (fun v : Pos=>(s,(i.1,v),j)) V1 i.2 := by
    have H := (V1.hasFDerivAt (x:=i.2)).add_const ((s,(i.1,0),j) : ℝ×Phase×Phase)
    convert H using 1
    funext v
    simp [V1]
  have h2 : HasFDerivAt (fun v : Pos=>(s,i,(j.1,v))) V2 j.2 := by
    have H := (V2.hasFDerivAt (x:=j.2)).add_const ((s,i,(j.1,0)) : ℝ×Phase×Phase)
    convert H using 1
    funext v
    simp [V2]
  have h3 : HasFDerivAt (fun x : Pos=>(s,(x,i.2),j)) X1 i.1 := by
    have H := (X1.hasFDerivAt (x:=i.1)).add_const ((s,(0,i.2),j) : ℝ×Phase×Phase)
    convert H using 1
    funext v
    simp [X1]
  have hm1 : MapsTo (fun v : Pos=>(s,(i.1,v),j)) univ (I ×ˢ (univ : Set (Phase×Phase))) := fun _ _=>⟨hs,mem_univ _⟩
  have hm2 : MapsTo (fun v : Pos=>(s,i,(j.1,v))) univ (I ×ˢ (univ : Set (Phase×Phase))) := fun _ _=>⟨hs,mem_univ _⟩
  have hm3 : MapsTo (fun x : Pos=>(s,(x,i.2),j)) univ (I ×ˢ (univ : Set (Phase×Phase))) := fun _ _=>⟨hs,mem_univ _⟩
  have H1 := hJ.comp i.2 h1.hasFDerivWithinAt hm1
  have H2 := hJ.comp j.2 h2.hasFDerivWithinAt hm2
  have H3 := hJ.comp i.1 h3.hasFDerivWithinAt hm3
  rw [hasFDerivWithinAt_univ] at H1 H2 H3
  refine ⟨?_,?_,?_⟩
  · intro w
    have hh := H1.fderiv
    change fderiv ℝ (fun v : Pos=>F s (i.1,v) j) i.2=J.comp V1 at hh
    rw [hh]
    rfl
  · intro w
    have hh := H2.fderiv
    change fderiv ℝ (fun v : Pos=>F s i (j.1,v)) j.2=J.comp V2 at hh
    rw [hh]
    rfl
  · intro w
    have hh := H3.fderiv
    change fderiv ℝ (fun x : Pos=>F s (x,i.2) j) i.1=J.comp X1 at hh
    rw [hh]
    rfl
end RieszChaos.ProofsB
