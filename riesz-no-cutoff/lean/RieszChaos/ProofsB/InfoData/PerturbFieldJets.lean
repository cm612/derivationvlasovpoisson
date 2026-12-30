module
public import RieszChaos.ProofsB.InfoData.PerturbDensityJets
public import RieszChaos.ProofsB.InfoData.PerturbKernelJets

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ContDiff

/-- Exact manuscript X_r-to-C^r field estimate, at every order.
The constant depends only on r (in fact the component estimates
are order independent) and not on m, ell, L, or the frozen values. -/
theorem w1_weighted_field_jets (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ),
      0 ≤ A → ContDiff ℝ r (f t) →
      (∀ j ≤ r,∀ z,japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖≤A) →
      ContDiff ℝ r (rieszField 2 f t) ∧
      (∀ j ≤ r,∀ x,‖iteratedFDeriv ℝ j (rieszField 2 f t) x‖≤C*A) ∧
      ∀ x y : Pos,‖x-y‖≤1 →
        ‖iteratedFDeriv ℝ r (rieszField 2 f t) x-
          iteratedFDeriv ℝ r (rieszField 2 f t) y‖≤C*A*‖x-y‖^(1/2:ℝ) := by
  obtain ⟨C₁,hC₁,hρ⟩ := w1_weighted_density_jets r
  obtain ⟨C₂,hC₂,hE⟩ := kernelConv_holder_top r
  refine ⟨C₂*C₁,mul_nonneg hC₂ hC₁,?_⟩
  intro A f t hA hf hbd
  obtain ⟨hc,hR,hi,hI⟩ := hρ A (f t) hA hf hbd
  obtain ⟨hd,hdb,hH⟩ := hE _ _ hc hi hR hI
  rw [w1_riesz_coulomb_field,CoulombCutoff.selfField_eq_kernelConv]
  exact ⟨hd,fun j hj x=>(hdb j hj x).trans_eq (by ring),
    fun x y hxy=>(hH x y hxy).trans_eq (by ring)⟩

end RieszChaos.ProofsB
