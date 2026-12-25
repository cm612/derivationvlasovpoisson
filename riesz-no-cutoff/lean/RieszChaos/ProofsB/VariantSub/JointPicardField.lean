module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.JointPicardReg
public import RieszChaos.ProofsB.InfoData.PerturbAugmentedFieldJet
public import RieszChaos.ProofsB.VariantSub.SelfFieldEachTime

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff
namespace VariantJointPicard

/-- Field-jet step of the actual Picard iteration. The constant
precedes the parameter dimension and every rank, and the estimate
can use a different continuous majorant at each order and time. -/
theorem field_step {J : ℕ} (k : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ {ell : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)}
      (P : VariantJointPicard J ell T R K A s) (n : ℕ) (B : ℝ) (hB : 0 ≤ B),
      (hreg : P.DensityReg n k)  → 
      (∀ j ≤ k,P.DensityBound n j (fun _=>B))  → 
      ∀ b : ℕ → ℝ → ℝ,(∀ j ≤ k,∀ t ∈ Icc 0 T,0 ≤ b j t)  → 
      (∀ j ≤ k,P.DensityBound n j (b j))  → 
      (∀ t,ContDiffOn ℝ k (P.phaseField n t) (s×ˢ univ)) ∧
      (∀ j ≤ k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.phaseField n q.1) q.2)
        (univ×ˢ (s×ˢ univ))) ∧
      (∀ t,ContDiffOn ℝ k (P.fullField n t) (s×ˢ univ)) ∧
      (∀ j ≤ k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.fullField n q.1) q.2)
        (univ×ˢ (s×ˢ univ))) ∧
      ∀ j ≤ k,1 ≤ j → ∀ t q,q.1 ∈ s → 
        ‖iteratedFDeriv ℝ j (P.phaseField n t) q‖ ≤ 1+C*b j |clampLE T t| ∧
        ‖iteratedFDeriv ℝ j (P.fullField n t) q‖ ≤ 1+C*b j |clampLE T t| := by
  obtain ⟨C,hC,H⟩ := variant_selfField_each_time k
  obtain ⟨D,hD,H'⟩ := variant_timed_selfField_jets k
  refine ⟨C,hC,?_⟩
  intro ell T R K A s P n B hB hreg hbound b hnon hb
  obtain ⟨hE,hEc,_⟩ := H' P.cutoff_tail P.alpha_lower P.alpha_upper P.rho_nonneg s P.s_open (P.f n) (fun _=>B) hreg.1 hreg.2
    (fun _ _=>hB) (fun j hj t q hq=>hbound j hj t q hq)
  have hEbound (j : ℕ) (hj : j ≤ k) (t : ℝ) (q : ParameterSpace ell×Pos) (hq : q.1 ∈ s) :
      ‖iteratedFDeriv ℝ j (P.force n t) q‖ ≤ C*b j |clampLE T t| :=
    (H P.cutoff_tail P.alpha_lower P.alpha_upper P.rho_nonneg s P.s_open (P.f n) t (fun j=>b j |clampLE T t|) (hreg.1 t)
      (fun j hj=>hnon j hj _ (P.clamp_abs_mem t)) (fun j hj q hq=>hb j hj t q hq)).2 j hj q hq
  obtain ⟨hF,hFc,hFb⟩ := w1_joint_vlasov_phase_jets k s P.s_open (P.force n) hE hEc
  obtain ⟨hG,hGc,hGb⟩ := w1_augmented_field_jets k s P.s_open (P.phaseField n) hF hFc
  refine ⟨hF,hFc,hG,hGc,?_⟩
  intro j hj hj1 t q hq
  have H := (hFb j hj hj1 t q hq).trans (add_le_add le_rfl (hEbound j hj t (q.1,q.2.1) hq))
  exact ⟨H,(hGb j hj t q hq).trans H⟩

end VariantJointPicard
end RieszChaos.ProofsB
