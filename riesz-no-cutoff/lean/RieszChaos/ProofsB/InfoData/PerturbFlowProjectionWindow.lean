module
public import RieszChaos.ProofsB.InfoData.PerturbFlowProjectionJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Same projection statement on an arbitrary time subset. This
avoids extending a path's ODE outside its authorized time window. -/
theorem w1_flow_projection_window {I P X : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℕ) (J : Set I) (s : Set P) (hs : IsOpen s)
    (ψ : I→P×X→X)
    (hreg : ∀ t∈J,ContDiffOn ℝ r (fun q : P×X=>(q.1,ψ t q)) (s×ˢ univ))
    (hc : ∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j
      (fun p : P×X=>(p.1,ψ q.1 p)) q.2) (J×ˢ (s×ˢ univ))) :
    (∀ t∈J,ContDiffOn ℝ r (ψ t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j (ψ q.1) q.2) (J×ˢ (s×ˢ univ))) ∧
    ∀ t∈J,∀ q : P×X,1≤r→q.1∈s→‖iteratedFDeriv ℝ 1 (fun p : P×X=>(p.1,ψ t p)) q‖≤
      max 1 ‖fderiv ℝ (ψ t) q‖ := by
  let V := P×X
  let U := s×ˢ (univ : Set X)
  let f := fun (t : J)=>ψ t
  have H := w1_flow_projection_jet r s hs f (fun t=>hreg t t.property)
    (fun j hj=>(hc j hj).comp (continuous_subtypeVal.prodMap continuous_id).continuousOn
      (fun q hq=>⟨q.1.property,hq.2⟩))
  refine ⟨fun t ht=>H.1 ⟨t,ht⟩,?_,fun t ht=>H.2.2 ⟨t,ht⟩⟩
  intro j hj
  rw [continuousOn_iff_continuous_restrict]
  let L : (J×ˢ U : Set (I×V))→(univ×ˢ U : Set (J×V)) :=
    fun q=>⟨(⟨q.1.1,q.2.1⟩,q.1.2),mem_univ _,q.2.2⟩
  have hL : Continuous L := ((continuous_fst.comp continuous_subtypeVal).subtype_mk
      (fun q=>q.2.1) |>.prodMk (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  exact ((continuousOn_iff_continuous_restrict.mp (H.2.1 j hj)).comp hL)

end RieszChaos.ProofsB
