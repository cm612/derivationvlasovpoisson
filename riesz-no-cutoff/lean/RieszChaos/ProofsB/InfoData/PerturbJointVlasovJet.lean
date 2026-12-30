module
public import RieszChaos.ProofsB.InfoData.PerturbTimedLinearJets

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Actual Vlasov phase vector field on the joint state. The positive
jets of the velocity term cost at most one, and those of the force
cost at most the same-order parameter-position derivative. -/
theorem w1_joint_vlasov_phase_jets {I P : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℕ) (s : Set P) (hs : IsOpen s)
    (E : I→P×Pos→Pos)
    (hE : ∀ t,ContDiffOn ℝ r (E t) (s×ˢ univ))
    (hEc : ∀ j≤r,ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (E q.1) q.2) (univ×ˢ (s×ˢ univ))) :
    let F := fun t (q : P×Phase)=>(q.2.2,E t (q.1,q.2.1))
    (∀ t,ContDiffOn ℝ r (F t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (F q.1) q.2) (univ×ˢ (s×ˢ univ))) ∧
    ∀ j≤r,1≤j→∀ t (q : P×Phase),q.1∈s→‖iteratedFDeriv ℝ j (F t) q‖≤
      1+‖iteratedFDeriv ℝ j (E t) (q.1,q.2.1)‖ := by
  dsimp only
  let V := P×Phase
  let L : V→L[ℝ] (P×Pos) := (ContinuousLinearMap.fst ℝ P Phase).prod
    ((ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ P Phase))
  let M : Pos→L[ℝ] Phase := ContinuousLinearMap.inr ℝ Pos Pos
  let B : V→L[ℝ] Phase := (ContinuousLinearMap.inl ℝ Pos Pos).comp
    ((ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ P Phase))
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖(q.1,q.2.1)‖≤1*‖q‖
    simp only [Prod.norm_def,one_mul]
    exact max_le_max le_rfl (le_max_left _ _)
  have hM : ‖M‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖((0:Pos),q)‖≤1*‖q‖
    simp [Prod.norm_def]
  have hB : ‖B‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖(q.2.2,(0:Pos))‖≤1*‖q‖
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hpre : L ⁻¹' (s×ˢ (univ : Set Pos))=s×ˢ (univ : Set Phase) := by
    ext q; change (q.1∈s ∧ q.2.1∈(univ : Set Pos)) ↔ q.1∈s ∧ q.2∈(univ : Set Phase); simp
  have H := w1_timed_linear_jets r (s×ˢ univ) (hs.prod isOpen_univ) E hE hEc L M hL hM
  dsimp only at H
  rw [hpre] at H
  have H' := w1_timed_add_linear_jets r _ (hs.prod isOpen_univ) _ H.1 H.2.1 B hB
  dsimp only at H'
  have he (t : I) : (fun q : V=>B q+M (E t (L q)))=fun q=>(q.2.2,E t (q.1,q.2.1)) := by
    funext q
    change (q.2.2,(0:Pos))+(0,E t (q.1,q.2.1))=_
    simp
  refine ⟨fun t=>he t ▸ H'.1 t,?_,?_⟩
  · intro j hj
    simpa only [he] using H'.2.1 j hj
  · intro j hj hj1 t q hq
    rw [←he]
    exact (H'.2.2 j hj hj1 t q ⟨hq,mem_univ _⟩).trans
      (add_le_add le_rfl (H.2.2 j hj t q ⟨hq,mem_univ _⟩))

end RieszChaos.ProofsB
