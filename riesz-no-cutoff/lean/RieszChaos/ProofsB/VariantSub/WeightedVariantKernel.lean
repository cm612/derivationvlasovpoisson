module

public import RieszChaos.ProofsB.VariantSub.KernelWeightedConvolution
public import RieszChaos.ProofsB.InfoData.PerturbJointField

/-! # Common weighted force bounds for every subcritical variant -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff

set_option maxHeartbeats 800000 in
theorem variant_weighted_kernel_integral :
    ∃ C : ℝ,0≤C ∧
      ∀ {α ρ : ℝ} {χ : ℝ→ℝ},VariantTailCutoff χ→1<α→α≤2→0≤ρ→
      Measurable (variantKernel α ρ χ) ∧
      ∀ x : Pos,
        Integrable (fun y : Pos=>‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) ∧
        ∫ y : Pos,‖variantKernel α ρ χ y‖*w1PosWeight (x-y)≤C := by
  obtain ⟨C,hC,hCoul⟩ := w1_weighted_kernel_integral
  let I := ∫ y : Pos,w1PosWeight y
  have hI : 0≤I := integral_nonneg w1_pos_weight_nonneg
  refine ⟨C+I,add_nonneg hC hI,?_⟩
  intro α ρ χ hχ hα hα₂ hρ
  have hK : Measurable (fun z=>variantKernel α ρ χ z) := by
    rcases hρ.eq_or_lt with hr|hr
    · simp only [←hr,variantKernel_of_zero_cutoff]
      exact measurable_rieszKernel _
    · simp only [variantKernel_of_pos hr]
      exact ((hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _)
        (fun z=>div_nonneg (norm_nonneg z) hr.le)).measurable.smul (measurable_rieszKernel _))
  refine ⟨hK,?_⟩
  intro x
  have hEq (y : Pos) : rieszKernel 2 y=CoulombCutoff.coulombKernel 1 y := by
    rw [show rieszKernel 2 y=RieszChaos.coulombKernel y from rfl,coulombKernel_eq_inv_cube]
    simp [CoulombCutoff.coulombKernel]
  let H (y : Pos) := ‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (x-y)+w1PosWeight (x-y)
  have hW := w1_pos_weight_integrable.comp_sub_left x
  have hH : Integrable H := (hCoul x).1.add hW
  have hle (y : Pos) : ‖variantKernel α ρ χ y‖*w1PosWeight (x-y)≤H y := by
    have hh := w1_variant_kernel_dom α ρ χ hχ ⟨hα,hα₂⟩ hρ y
    rw [hEq] at hh
    exact (mul_le_mul_of_nonneg_right hh (w1_pos_weight_nonneg _)).trans_eq (by dsimp [H]; ring)
  have hM : AEStronglyMeasurable (fun y : Pos=>‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) volume :=
    hK.norm.aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hIn := hH.mono' hM (ae_of_all _ fun y=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (w1_pos_weight_nonneg _))]
    exact hle y)
  refine ⟨hIn,(integral_mono hIn hH hle).trans ?_⟩
  dsimp [H]
  rw [integral_add (hCoul x).1 hW,integral_sub_left_eq_self]
  exact add_le_add (hCoul x).2 le_rfl

end RieszChaos.ProofsB
