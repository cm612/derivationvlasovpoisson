module
public import RieszChaos.ProofsB.InfoData.PerturbDensityJets
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

/-- Joint continuity in a time index of the differentiated integral.
The local dominating envelopes are uniform in time but can depend
on the center of the spatial/parameter ball. -/
theorem w1_timed_integral_jet {I P G : Type} [TopologicalSpace I]
    [FirstCountableTopology I] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (r : ℕ) (U : Set P) (hU : IsOpen U) (F : I→P→Pos→G)
    (hs : ∀ t,∀ᵐ v : Pos,ContDiffOn ℝ r (fun p=>F t p v) U)
    (hm : ∀ j≤r,∀ t p,p∈U→AEStronglyMeasurable
      (fun v : Pos=>iteratedFDeriv ℝ j (fun q=>F t q v) p) volume)
    (hc : ∀ j≤r,∀ᵐ v : Pos,ContinuousOn
      (fun q : I×P=>iteratedFDeriv ℝ j (fun p=>F q.1 p v) q.2) (univ×ˢ U))
    (hb : ∀ p∈U,∀ j≤r,∃ b : Pos→ℝ,Integrable b ∧
      ∀ᵐ v : Pos,∀ t q,q∈U∩ball p 1→‖iteratedFDeriv ℝ j (fun x=>F t x v) q‖≤b v) :
    (∀ t,ContDiffOn ℝ r (fun p=>∫ v : Pos,F t p v) U) ∧
    (∀ j≤r,∀ t p,p∈U→iteratedFDeriv ℝ j (fun q=>∫ v : Pos,F t q v) p =
      ∫ v : Pos,iteratedFDeriv ℝ j (fun q=>F t q v) p) ∧
    ∀ j≤r,ContinuousOn (fun q : I×P=>iteratedFDeriv ℝ j
      (fun p=>∫ v : Pos,F q.1 p v) q.2) (univ×ˢ U) := by
  have H (t : I) (p : P) (hp : p∈U) :=
    contDiffOn_integral_of_dom (U:=U∩ball p 1) (hU.inter (isOpen_ball : IsOpen (ball p 1)))
      (F:=F t) (n:=r)
      ((hs t).mono fun v hv=>hv.mono inter_subset_left)
      (fun j hj q hq=>hm j hj t q hq.1)
      (fun j hj=>by
        obtain ⟨b,hi,hb'⟩ := hb p hp j hj
        exact ⟨b,hi,hb'.mono fun v hv q hq=>hv t q hq⟩)
  have hformula : ∀ j≤r,∀ t p,p∈U→iteratedFDeriv ℝ j (fun q=>∫ v : Pos,F t q v) p =
      ∫ v : Pos,iteratedFDeriv ℝ j (fun q=>F t q v) p := by
    intro j hj t p hp
    exact (H t p hp).2 j hj p ⟨hp,mem_ball_self one_pos⟩
  refine ⟨?_,hformula,?_⟩
  · intro t p hp
    exact ((H t p hp).1.contDiffAt ((hU.inter isOpen_ball).mem_nhds
      ⟨hp,mem_ball_self one_pos⟩)).contDiffWithinAt
  · intro j hj x hx
    let W := (univ : Set I)×ˢ (U∩ball x.2 1)
    have hW : IsOpen W := isOpen_univ.prod (hU.inter isOpen_ball)
    have hxW : x∈W := ⟨mem_univ _,hx.2,mem_ball_self one_pos⟩
    obtain ⟨b,hi,hb'⟩ := hb x.2 hx.2 j hj
    have hcont : ContinuousOn (fun q : I×P=>∫ v : Pos,
        iteratedFDeriv ℝ j (fun p=>F q.1 p v) q.2) W := by
      apply continuousOn_of_dominated (bound:=b)
      · intro q hq
        exact hm j hj q.1 q.2 hq.2.1
      · intro q hq
        exact hb'.mono fun v hv=>hv q.1 q.2 hq.2
      · exact hi
      · exact (hc j hj).mono fun v hv=>hv.mono (fun q hq=>⟨hq.1,hq.2.1⟩)
    have hcont' := hcont.congr (fun q hq=>hformula j hj q.1 q.2 hq.2.1)
    exact (hcont'.continuousAt (hW.mem_nhds hxW)).continuousWithinAt

end RieszChaos.ProofsB
