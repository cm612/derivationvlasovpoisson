module
public import RieszChaos.ProofsB.Mid.MidShiftedTransportDifferentials
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Chain rule on the actual shifted path, not at a frozen shift.
The time derivative of the impulse is retained exactly. -/
theorem mid_shifted_path_derivative {I : Set ℝ} {s a : ℝ} (hs : s∈I)
    (p : ℝ→Phase→Phase→ℝ) (A : ℝ→Phase→Phase→Pos)
    (xi xj xk : ℝ→Phase) (fi fj fk : Phase)
    (hi : HasDerivWithinAt xi fi I s) (hj : HasDerivWithinAt xj fj I s) (hk : HasDerivWithinAt xk fk I s)
    (P Pp : (ℝ×Phase×Phase)→L[ℝ]ℝ) (J : (ℝ×Phase×Phase)→L[ℝ]Pos)
    (hp : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) P (I ×ˢ (univ : Set (Phase×Phase))) (s,xi s,xj s))
    (hA : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2) J (I ×ˢ (univ : Set (Phase×Phase))) (s,xi s,xk s))
    (hpp : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) Pp (I ×ˢ (univ : Set (Phase×Phase)))
      (s,((xi s).1,(xi s).2+a•A s (xi s) (xk s)),xj s)) :
    HasDerivWithinAt (fun r=>p r ((xi r).1,(xi r).2+a•A r (xi r) (xk r)) (xj r)-p r (xi r) (xj r))
      (Pp (1,(fi.1,fi.2+a•J (1,fi,fk)),fj)-P (1,fi,fj)) I s := by
  have ht : HasDerivWithinAt (fun r : ℝ=>r) 1 I s := hasDerivWithinAt_id s I
  have hpair (x y : ℝ→Phase) (u v : Phase) (hx : HasDerivWithinAt x u I s) (hy : HasDerivWithinAt y v I s) :
      HasDerivWithinAt (fun r=>(r,x r,y r)) (1,u,v) I s := ht.prodMk (hx.prodMk hy)
  have hmap (x y : ℝ→Phase) : MapsTo (fun r=>(r,x r,y r)) I (I ×ˢ (univ : Set (Phase×Phase))) := fun r hr=>⟨hr,mem_univ _⟩
  have hAd := hA.comp_hasDerivWithinAt s (hpair xi xk fi fk hi hk) (hmap xi xk)
  have hp0 := hp.comp_hasDerivWithinAt s (hpair xi xj fi fj hi hj) (hmap xi xj)
  let xs (r : ℝ) := ((xi r).1,(xi r).2+a•A r (xi r) (xk r))
  have hxs : HasDerivWithinAt xs (fi.1,fi.2+a•J (1,fi,fk)) I s := by
    have hfst : HasDerivWithinAt (fun r=>(xi r).1) fi.1 I s :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt s hi
    have hsnd : HasDerivWithinAt (fun r=>(xi r).2) fi.2 I s :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt s hi
    have ha : HasDerivWithinAt (fun r=>a•A r (xi r) (xk r)) (a•J (1,fi,fk)) I s := hAd.const_smul a
    exact hfst.prodMk (hsnd.add ha)
  have hp1 := hpp.comp_hasDerivWithinAt s (hpair xs xj _ fj hxs hj) (hmap xs xj)
  exact hp1.sub hp0
end RieszChaos.ProofsB
