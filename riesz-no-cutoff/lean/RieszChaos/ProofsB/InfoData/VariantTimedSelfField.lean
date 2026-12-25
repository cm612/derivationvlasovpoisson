module
public import RieszChaos.ProofsB.InfoData.PerturbTimedDensityJet
public import RieszChaos.ProofsB.InfoData.VariantTimedFieldJets
public import RieszChaos.ProofsB.InfoData.PerturbJointDensityUniform

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Actual variant self-field of the parameter-indexed densities, not a modified
kernel or smoothed surrogate. Smoothness and the same-order norm bound
follow by the two successive dominated integrations. -/
theorem w1_variant_timed_selfField_jets (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (s : Set P) (hs : IsOpen s) (f : P→ℝ→Phase→ℝ) (A : ℕ→ℝ),
      (∀ t,ContDiffOn ℝ r (fun q : P×Phase=>f q.1 t q.2) (s×ˢ univ)) →
      (∀ j≤r,ContinuousOn (fun q : ℝ×(P×Phase)=>iteratedFDeriv ℝ j
        (fun p : P×Phase=>f p.1 q.1 p.2) q.2) (univ×ˢ (s×ˢ univ))) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ t (p : P×Phase),p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j
        (fun q : P×Phase=>f q.1 t q.2) p‖≤A j) →
      (∀ t,ContDiffOn ℝ r (fun p : P×Pos=>variantRieszField α ρ χ (f p.1) t p.2) (s×ˢ univ)) ∧
      (∀ j≤r,ContinuousOn (fun q : ℝ×(P×Pos)=>iteratedFDeriv ℝ j
        (fun p : P×Pos=>variantRieszField α ρ χ (f p.1) q.1 p.2) q.2) (univ×ˢ (s×ˢ univ))) ∧
      ∀ j≤r,∀ t (p : P×Pos),p.1∈s→‖iteratedFDeriv ℝ j
        (fun q : P×Pos=>variantRieszField α ρ χ (f q.1) t q.2) p‖≤C*A j := by
  obtain ⟨D,hD,hDdata⟩ := w1_joint_density_jets_uniform r
  obtain ⟨K,hK,hKdata⟩ := w1_variant_kernel_jets_uniform r
  refine ⟨K*D,mul_nonneg hK hD,?_⟩
  intro α ρ χ hχ hα hρ P _ _ s hs f A hf hfc hA hb
  let F := fun (t : ℝ) (q : P×Phase)=>f q.1 t q.2
  let g := fun (t : ℝ) (q : P×Pos)=>∫ v : Pos,F t (q.1,q.2,v)
  have hg (t : ℝ) := hDdata s hs (F t) A (hf t) hA (fun j hj p hp=>hb j hj t p hp)
  have hG : ∀ t,ContDiffOn ℝ r (g t) (s×ˢ univ) := fun t=>(hg t).1
  have hGc := w1_timed_density_jet r s hs F A hf hfc hA hb
  have hGb : ∀ j≤r,∀ t (p : P×Pos),p.1∈s→‖iteratedFDeriv ℝ j (g t) p‖≤D*A j*w1PosWeight p.2 :=
    fun j hj t p hp=>(hg t).2 j hj p hp
  have hKreg (t : ℝ) := hKdata α ρ χ hχ hα hρ s hs (g t) (fun j=>D*A j) (hG t)
      (fun j hj=>mul_nonneg hD (hA j hj)) (fun j hj p hp=>hGb j hj t p hp)
  have hKc := w1_variant_timed_kernel_jet α ρ χ hχ hα hρ r s hs g (fun j=>D*A j) hG hGc
    (fun j hj=>mul_nonneg hD (hA j hj)) hGb
  have he (t : ℝ) : (fun p : P×Pos=>variantRieszField α ρ χ (f p.1) t p.2)=w1_variantJointKernelConv α ρ χ (g t) := by
    funext p
    unfold variantRieszField RieszChaos.spatialDensity w1_variantJointKernelConv g F
    rw [←integral_sub_left_eq_self (fun y : Pos=>(∫ v : Pos,f p.1 t (y,v)) • variantKernel α ρ χ (p.2-y)) volume p.2]
    simp only [sub_sub_cancel]
  refine ⟨fun t=>(he t).symm ▸ (hKreg t).1,?_,?_⟩
  · intro j hj
    simpa only [he] using hKc j hj
  · intro j hj t p hp
    rw [he]
    exact ((hKreg t).2 j hj p hp).trans_eq (by ring)

end RieszChaos.ProofsB
