module
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets
public import RieszChaos.ProofsB.InfoData.PerturbJointDensityUniform

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Actual K_N self field, both parameter and phase derivatives,
same-order estimate with constant uniform in the force exponent and
cutoff, and parameter dimension. -/
theorem w1_variant_selfField_each_time (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (s : Set P) (hs : IsOpen s) (f : P→ℝ→Phase→ℝ) (t : ℝ) (A : ℕ→ℝ),
      ContDiffOn ℝ r (fun q : P×Phase=>f q.1 t q.2) (s×ˢ univ) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ p : P×Phase,p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j
        (fun q : P×Phase=>f q.1 t q.2) p‖≤A j) →
      (ContDiffOn ℝ r (fun p : P×Pos=>variantRieszField α ρ χ (f p.1) t p.2) (s×ˢ univ)) ∧
      ∀ j≤r,∀ p : P×Pos,p.1∈s→‖iteratedFDeriv ℝ j
        (fun q : P×Pos=>variantRieszField α ρ χ (f q.1) t q.2) p‖≤C*A j := by
  obtain ⟨D,hD,hDdata⟩ := w1_joint_density_jets_uniform r
  obtain ⟨K,hK,hKdata⟩ := w1_variant_kernel_jets_uniform r
  refine ⟨K*D,mul_nonneg hK hD,?_⟩
  intro α ρ χ hχ hα hρ P _ _ s hs f t A hf hA hb
  let F := fun (q : P×Phase)=>f q.1 t q.2
  let g := fun (q : P×Pos)=>∫ v : Pos,F (q.1,q.2,v)
  have hg := hDdata s hs F A hf hA hb
  have hKreg := hKdata α ρ χ hχ hα hρ s hs g (fun j=>D*A j) hg.1
      (fun j hj=>mul_nonneg hD (hA j hj)) (fun j hj p hp=>hg.2 j hj p hp)
  have he : (fun p : P×Pos=>variantRieszField α ρ χ (f p.1) t p.2)=w1_variantJointKernelConv α ρ χ g := by
    funext p
    unfold variantRieszField RieszChaos.spatialDensity w1_variantJointKernelConv g F
    rw [←integral_sub_left_eq_self (fun y : Pos=>(∫ v : Pos,f p.1 t (y,v)) • variantKernel α ρ χ (p.2-y)) volume p.2]
    simp only [sub_sub_cancel]
  refine ⟨he.symm ▸ hKreg.1,?_⟩
  intro j hj p hp
  rw [he]
  exact (hKreg.2 j hj p hp).trans_eq (by ring)

end RieszChaos.ProofsB
