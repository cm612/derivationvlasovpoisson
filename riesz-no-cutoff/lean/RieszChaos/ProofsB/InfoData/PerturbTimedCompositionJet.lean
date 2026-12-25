module
public import RieszChaos.ProofsB.InfoData.PerturbTopJet
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Joint time continuity of every jet of composed maps on open domains.
The Faà di Bruno formula gives a finite sum of continuous multilinear
evaluations, so there is no additional derivative assumption. -/
theorem w1_timed_comp_jet {I E F G : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (r : ℕ) (s : Set E) (u : Set F)
    (hs : IsOpen s) (hu : IsOpen u) (f : I→E→F) (g : I→F→G)
    (hmap : ∀ t,MapsTo (f t) s u)
    (hf : ∀ t,ContDiffOn ℝ r (f t) s) (hg : ∀ t,ContDiffOn ℝ r (g t) u)
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ s))
    (hgc : ∀ j≤r,ContinuousOn (fun q : I×F=>iteratedFDeriv ℝ j (g q.1) q.2) (univ×ˢ u)) :
    (∀ t,ContDiffOn ℝ r (g t ∘ f t) s) ∧
    ∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (g q.1 ∘ f q.1) q.2) (univ×ˢ s) := by
  classical
  refine ⟨fun t=>(hg t).comp (hf t) (hmap t),?_⟩
  have hfc0 : ContinuousOn (fun q : I×E=>f q.1 q.2) (univ×ˢ s) := by
    have h := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hfc 0 (Nat.zero_le _))
    exact h.congr fun q hq=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]
  intro j hj
  have H (p : OrderedFinpartition j) :
      ContinuousOn (fun q : I×E=>p.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ p.length (g q.1) (f q.1 q.2))
        (fun i=>iteratedFDeriv ℝ (p.partSize i) (f q.1) q.2)) (univ×ˢ s) := by
    have ho : ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ p.length (g q.1) (f q.1 q.2)) (univ×ˢ s) :=
      (hgc p.length (p.length_le.trans hj)).comp (continuous_fst.continuousOn.prodMk hfc0)
        (fun q hq=>⟨hq.1,hmap q.1 hq.2⟩)
    have hi : ContinuousOn (fun q : I×E=>fun i : Fin p.length=>iteratedFDeriv ℝ (p.partSize i) (f q.1) q.2) (univ×ˢ s) :=
      continuousOn_pi.mpr (fun i=>hfc (p.partSize i) ((p.partSize_le i).trans hj))
    have hL := (p.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp_continuousOn ho
    simpa only [Function.comp_apply,OrderedFinpartition.compAlongOrderedFinpartitionL_apply] using hL.eval hi
  have hc : ContinuousOn (fun q : I×E=>∑ p : OrderedFinpartition j,p.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ p.length (g q.1) (f q.1 q.2))
      (fun i=>iteratedFDeriv ℝ (p.partSize i) (f q.1) q.2)) (univ×ˢ s) :=
    continuousOn_finsetSum _ (fun p _=>H p)
  refine hc.congr ?_
  intro q hq
  dsimp only
  rw [iteratedFDeriv_comp ((hg q.1).contDiffAt (hu.mem_nhds (hmap q.1 hq.2)))
    ((hf q.1).contDiffAt (hs.mem_nhds hq.2)) (by exact_mod_cast hj)]
  rfl

end RieszChaos.ProofsB
