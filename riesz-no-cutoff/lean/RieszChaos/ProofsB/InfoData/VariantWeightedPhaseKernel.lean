module
public import RieszChaos.ProofsB.InfoData.VariantWeightedKernel
public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Dominating envelope for differentiation under the actual K_N field
integral: phase weight times the force, uniform over all cutoffs. -/
theorem w1_variant_weighted_phase_kernel {α ρ : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ) (x : Pos) :
    Integrable (fun z : Phase=>w1PhaseWeight z*‖variantKernel α ρ χ (x-z.1)‖) := by
  have hKm := w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ
  obtain ⟨K,hK,H⟩ := w1_variant_weighted_kernel_integral
  have hX : Integrable (fun y : Pos=>w1PosWeight y*‖variantKernel α ρ χ (x-y)‖) := by
    have H' := ((H α ρ χ hχ hα hρ x).1).comp_sub_left x
    simpa only [Function.comp_apply,sub_sub_cancel,mul_comm] using H'
  have hprod : Integrable (fun z : Phase=>(w1PosWeight z.1*‖variantKernel α ρ χ (x-z.1)‖)*w1PosWeight z.2) := by
    rw [Measure.volume_eq_prod]
    exact hX.mul_prod w1_pos_weight_integrable
  have hW : Continuous w1PhaseWeight := (japaneseBracket_continuous.pow 10).inv₀ (fun z=>pow_ne_zero _ (japaneseBracket_pos z).ne')
  have hm : Measurable (fun z : Phase=>w1PhaseWeight z*‖variantKernel α ρ χ (x-z.1)‖) :=
    hW.measurable.mul ((hKm.comp (measurable_const.sub measurable_fst)).norm)
  apply (hprod.const_mul 256).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun z=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (w1_phase_weight_slow.1 _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_right (w1_phase_weight_product z.1 z.2) (norm_nonneg _)).trans_eq (by ring)

end RieszChaos.ProofsB
