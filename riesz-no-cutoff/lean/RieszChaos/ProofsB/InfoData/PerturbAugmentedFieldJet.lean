module
public import RieszChaos.ProofsB.InfoData.PerturbJointVlasovJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- The augmented field has an identically zero parameter velocity.
Embedding the physical field costs no factor in any derivative norm. -/
theorem w1_augmented_field_jets {I P : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℕ) (s : Set P) (hs : IsOpen s)
    (F : I→P×Phase→Phase)
    (hF : ∀ t,ContDiffOn ℝ r (F t) (s×ˢ univ))
    (hFc : ∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (F q.1) q.2) (univ×ˢ (s×ˢ univ))) :
    let G := fun t (q : P×Phase)=>((0:P),F t q)
    (∀ t,ContDiffOn ℝ r (G t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (G q.1) q.2) (univ×ˢ (s×ˢ univ))) ∧
    ∀ j≤r,∀ t (q : P×Phase),q.1∈s→‖iteratedFDeriv ℝ j (G t) q‖≤‖iteratedFDeriv ℝ j (F t) q‖ := by
  dsimp only
  let V := P×Phase
  let A : V→L[ℝ] V := ContinuousLinearMap.id ℝ V
  let M : Phase→L[ℝ] V := ContinuousLinearMap.inr ℝ P Phase
  have hA : ‖A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q; change ‖q‖≤1*‖q‖; rw [one_mul]
  have hM : ‖M‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q; change ‖((0:P),q)‖≤1*‖q‖
    simp [Prod.norm_def]
  have hpre : A ⁻¹' (s×ˢ (univ : Set Phase))=s×ˢ (univ : Set Phase) := rfl
  have H := w1_timed_linear_jets r (s×ˢ univ) (hs.prod isOpen_univ) F hF hFc A M hA hM
  dsimp only at H
  rw [hpre] at H
  exact ⟨H.1,H.2.1,fun j hj t q hq=>H.2.2 j hj t q ⟨hq,mem_univ _⟩⟩

end RieszChaos.ProofsB
