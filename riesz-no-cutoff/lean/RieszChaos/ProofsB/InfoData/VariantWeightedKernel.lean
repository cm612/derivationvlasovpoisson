module
public import RieszChaos.ProofsB.InfoData.VariantForceRow
public import RieszChaos.ProofsB.InfoData.PerturbJointField

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- The same integrable translated-weight majorant for every allowed
subcritical variant kernel, including zero cutoff. This is the
input needed to carry the actual parametric Picard estimates to K_N. -/
theorem w1_variant_weighted_kernel_integral :
    ∃ C : ℝ,0≤C ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,
      VariantTailCutoff χ → (1<α ∧ α≤2) → 0≤ρ →
      ∀ x : Pos,Integrable (fun y : Pos=>‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) ∧
        ∫ y : Pos,‖variantKernel α ρ χ y‖*w1PosWeight (x-y)≤C := by
  obtain ⟨C,hC,hCint⟩ := w1_weighted_kernel_integral
  let I := ∫ y : Pos,w1PosWeight y
  have hI : 0≤I := integral_nonneg w1_pos_weight_nonneg
  refine ⟨C+I,add_nonneg hC hI,?_⟩
  intro α ρ χ hχ hα hρ x
  have he (y : Pos) : ‖rieszKernel 2 y‖=‖CoulombCutoff.coulombKernel 1 y‖ := by
    rw [CoulombCutoff.norm_coulombKernel_eq]
    by_cases hy : y=0
    · simp [hy,rieszKernel_zero]
    · rw [norm_rieszKernel 2 hy,abs_one,one_mul]
  have hdom (y : Pos) : ‖variantKernel α ρ χ y‖*w1PosWeight (x-y)≤
      ‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (x-y)+w1PosWeight (x-y) := by
    have H := w1_variant_kernel_dom α ρ χ hχ hα hρ y
    rw [he] at H
    exact (mul_le_mul_of_nonneg_right H (w1_pos_weight_nonneg _)).trans_eq (by ring)
  have hi : Integrable (fun y : Pos=>w1PosWeight (x-y)) := w1_pos_weight_integrable.comp_sub_left x
  have hm : AEStronglyMeasurable (fun y : Pos=>‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) volume :=
    ((w1_variant_kernel_norm_measurable α ρ χ hχ hα.1 hρ).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  have ha : Integrable (fun y : Pos=>‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) := by
    apply ((hCint x).1.add hi).mono' hm
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (w1_pos_weight_nonneg _))]
    exact hdom y
  refine ⟨ha,?_⟩
  calc
    _ ≤ ∫ y : Pos,‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (x-y)+w1PosWeight (x-y) :=
      integral_mono ha ((hCint x).1.add hi) hdom
    _ ≤ _ := by
      rw [integral_add (hCint x).1 hi,integral_sub_left_eq_self]
      exact add_le_add (hCint x).2 le_rfl

end RieszChaos.ProofsB
