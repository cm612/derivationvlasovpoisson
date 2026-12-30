module
public import RieszChaos.ProofsB.InfoData.PerturbTimedLinearJets

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Projection from the joint flow to its phase component preserves
regularity and all timed joint derivatives, and conversely the
full first derivative is bounded by max(1, phase derivative). -/
theorem w1_flow_projection_jet {I P X : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℕ) (s : Set P) (hs : IsOpen s)
    (ψ : I→P×X→X)
    (hreg : ∀ t,ContDiffOn ℝ r (fun q : P×X=>(q.1,ψ t q)) (s×ˢ univ))
    (hc : ∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j
      (fun p : P×X=>(p.1,ψ q.1 p)) q.2) (univ×ˢ (s×ˢ univ))) :
    (∀ t,ContDiffOn ℝ r (ψ t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j (ψ q.1) q.2) (univ×ˢ (s×ˢ univ))) ∧
    ∀ t (q : P×X),1≤r→q.1∈s→‖iteratedFDeriv ℝ 1 (fun p : P×X=>(p.1,ψ t p)) q‖≤
      max 1 ‖fderiv ℝ (ψ t) q‖ := by
  let V := P×X
  let U := s×ˢ (univ : Set X)
  let g := fun t (q : V)=>(q.1,ψ t q)
  let L : V→L[ℝ] V := ContinuousLinearMap.id ℝ V
  let M : V→L[ℝ] X := ContinuousLinearMap.snd ℝ P X
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q; change ‖q‖≤1*‖q‖; rw [one_mul]
  have hM : ‖M‖≤1 := ContinuousLinearMap.norm_snd_le _ _ _
  have H := w1_timed_linear_jets r U (hs.prod isOpen_univ) g hreg hc L M hL hM
  dsimp only at H
  have he : L ⁻¹' U=U := rfl
  rw [he] at H
  refine ⟨H.1,H.2.1,?_⟩
  intro t q hr hq
  have hψ : ContDiffAt ℝ r (ψ t) q := (H.1 t).contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩)
  rw [iteratedFDeriv_prodMk contDiff_fst.contDiffAt hψ (by exact_mod_cast hr)]
  apply (w1_multilinear_prod_bound _ _).trans
  rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_one,
    show (Prod.fst : V→P)=⇑(ContinuousLinearMap.fst ℝ P X) from rfl,ContinuousLinearMap.fderiv]
  exact max_le_max (ContinuousLinearMap.norm_fst_le _ _ _) le_rfl

end RieszChaos.ProofsB
