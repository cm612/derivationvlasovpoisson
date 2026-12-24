module
public import RepulsiveChaos.Setting.Basic
public import RepulsiveChaos.Blocks.Scaling.Force

@[expose] public section
namespace RepulsiveChaos

open scoped Gradient
open InnerProductSpace

/-- Gradient under a scalar dilation of the argument (no differentiability hypothesis needed). -/
lemma rs_grad_comp_smul (F : Pos → ℝ) (W : ℝ) (hW : W ≠ 0) (v : Pos) :
    gradient (fun w => F (W • w)) v = W • gradient F (W • v) := by
  have hL : HasFDerivAt (fun w : Pos => W • w) (W • ContinuousLinearMap.id ℝ Pos) v :=
    (hasFDerivAt_id v).const_smul W
  by_cases hd : DifferentiableAt ℝ F (W • v)
  · have hcomp : HasFDerivAt (fun w => F (W • w))
        ((fderiv ℝ F (W • v)).comp (W • ContinuousLinearMap.id ℝ Pos)) v :=
      hd.hasFDerivAt.comp v hL
    have hdual : fderiv ℝ (fun w => F (W • w)) v = W • fderiv ℝ F (W • v) := by
      rw [hcomp.fderiv]
      ext y
      simp
    apply (toDual ℝ Pos).injective
    rw [toDual_gradient, hdual, map_smul, toDual_gradient]
  · have hnd : ¬ DifferentiableAt ℝ (fun w => F (W • w)) v := by
      intro h
      apply hd
      have h' : DifferentiableAt ℝ (fun y : Pos => F (W • (W⁻¹ • y))) (W • v) := by
        have hf : DifferentiableAt ℝ (fun y : Pos => W⁻¹ • y) (W • v) :=
          (differentiableAt_id.const_smul W⁻¹)
        have hg : DifferentiableAt ℝ (fun w => F (W • w)) (W⁻¹ • (W • v)) := by
          rw [inv_smul_smul₀ hW]
          exact h
        exact hg.comp (W • v) hf
      have hfun : (fun y : Pos => F (W • (W⁻¹ • y))) = F := by
        funext y
        rw [smul_smul, mul_inv_cancel₀ hW, one_smul]
      rw [hfun] at h'
      exact h'
    rw [gradient_eq_zero_of_not_differentiableAt hnd, gradient_eq_zero_of_not_differentiableAt hd,
      smul_zero]

/-- Gradient of a constant multiple (no differentiability hypothesis needed). -/
lemma rs_grad_const_mul (c : ℝ) (F : Pos → ℝ) (y : Pos) :
    gradient (fun w => c * F w) y = c • gradient F y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [gradient]
  by_cases hd : DifferentiableAt ℝ F y
  · apply (toDual ℝ Pos).injective
    rw [toDual_gradient, map_smul, toDual_gradient]
    rw [fderiv_const_mul hd]
  · have hnd : ¬ DifferentiableAt ℝ (fun w => c * F w) y := by
      intro h
      apply hd
      have h' := h.const_mul c⁻¹
      have hfun : (fun w => c⁻¹ * (c * F w)) = F := by
        funext w
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [hfun] at h'
      exact h'
    rw [gradient_eq_zero_of_not_differentiableAt hnd, gradient_eq_zero_of_not_differentiableAt hd,
      smul_zero]

end RepulsiveChaos
