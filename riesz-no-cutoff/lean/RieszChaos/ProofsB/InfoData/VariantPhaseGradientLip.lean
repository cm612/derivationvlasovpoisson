module
public import RieszChaos.ProofsB.InfoData.VariantVelocityParameterContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Uniform phase rank two controls the genuine phase gradient globally. -/
theorem w1_variant_phase_gradient_lipschitz (f : Phase→ℝ) (hf : ContDiff ℝ 2 f)
    {A : ℝ} (hA : 0≤A) (hb : ∀ z,‖iteratedFDeriv ℝ 2 f z‖≤A) :
    ∀ x y,‖fderiv ℝ f y-fderiv ℝ f x‖≤A*‖y-x‖ := by
  intro x y
  have H := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(hf.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) z))
    (fun z _=>by rw [norm_fderiv_iteratedFDeriv]; exact hb z) (mem_univ x) (mem_univ y)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let q : Fin 1→Phase := fun _=>v
  have h := (iteratedFDeriv ℝ 1 f y-iteratedFDeriv ℝ 1 f x).le_opNorm q
  rw [ContinuousMultilinearMap.sub_apply,iteratedFDeriv_one_apply,iteratedFDeriv_one_apply] at h
  change ‖fderiv ℝ f y v-fderiv ℝ f x v‖≤_ at h
  have he : (∏ i : Fin 1,‖q i‖)=‖v‖ := by simp [q]
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))

end RieszChaos.ProofsB
