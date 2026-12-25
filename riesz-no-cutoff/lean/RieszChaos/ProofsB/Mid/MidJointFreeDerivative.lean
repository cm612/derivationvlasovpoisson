module
public import RieszChaos.ProofsB.Mid.MidShiftedPathDerivative
public import RieszChaos.ProofsB.Mid.MidN2FreeDrift
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 800000
set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 8
/-- Compare a within-time joint spatial derivative with the checked
drift along independent characteristics. Uses uniqueness on Icc 0 T,
so the result is valid also at the two endpoints. -/
theorem mid_joint_free_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hT : 0<T) (hframe : IsVlasovFrame α T f Φ)
    (F : ℝ→Phase→Phase→E) {s : ℝ} (hs : s∈Icc 0 T) (i j : Phase)
    (J : (ℝ×Phase×Phase)→L[ℝ]E)
    (hJ : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>F q.1 q.2.1 q.2.2) J
        (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) (s,i,j)) (U : E)
    (hfree : HasDerivWithinAt (fun t=>F t (Φ t s i) (Φ t s j)) U (Icc 0 T) s) :
    J (1,vlasovField α f s i,vlasovField α f s j)=U := by
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hfi : HasDerivWithinAt (fun r=>Φ r s i) (vlasovField α f s i) (profileTimeInterval T) s := by
    have H := hframe.characteristics.deriv s hs' s hs' i
    rwa [hframe.characteristics.identity s hs' i] at H
  have hfj : HasDerivWithinAt (fun r=>Φ r s j) (vlasovField α f s j) (profileTimeInterval T) s := by
    have H := hframe.characteristics.deriv s hs' s hs' j
    rwa [hframe.characteristics.identity s hs' j] at H
  have hpair0 : HasDerivWithinAt (fun r=>(Φ r s i,Φ r s j)) (vlasovField α f s i,vlasovField α f s j) (profileTimeInterval T) s := hfi.prodMk hfj
  have htime : HasDerivWithinAt (fun r : ℝ=>r) 1 (profileTimeInterval T) s := hasDerivWithinAt_id s _
  have hpair : HasDerivWithinAt (fun r=>(r,Φ r s i,Φ r s j)) (1,vlasovField α f s i,vlasovField α f s j) (profileTimeInterval T) s :=
    htime.prodMk hpair0
  have hm : MapsTo (fun r=>(r,Φ r s i,Φ r s j)) (profileTimeInterval T)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) := fun _ hr=>⟨hr,mem_univ _⟩
  have H := hJ.comp_hasDerivWithinAt_of_eq s hpair hm
    (by rw [hframe.characteristics.identity s hs',hframe.characteristics.identity s hs'])
  have H' := H.mono (show Icc (0:ℝ) T ⊆ profileTimeInterval T from fun t ht=>⟨ht.1,by linarith [ht.2]⟩)
  have hunique : UniqueDiffWithinAt ℝ (Icc 0 T) s := (uniqueDiffOn_Icc hT) s hs
  exact (H'.derivWithin hunique).symm.trans (hfree.derivWithin hunique)
end RieszChaos.ProofsB
