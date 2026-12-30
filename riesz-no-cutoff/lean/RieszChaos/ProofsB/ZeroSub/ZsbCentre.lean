module

public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.Proofs.Centring

/-! # Regularised force centring under a probability density -/
@[expose] public section

open MeasureTheory Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T R t : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

theorem zsb_reg_integrable (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (hf : ZerProbDens (f t)) (hm : Measurable (f t)) (x : Pos) :
    Integrable (fun z : Phase => f t z • regularisedKernel α χ R (x - z.1)) := by
  refine Integrable.mono' (hf.2.1.const_mul (R ^ (-α))) ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (hm.smul ((pr_regKernel_measurable hχ hR).comp
      (measurable_const.sub measurable_fst))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (hf.1 _), mul_comm (R ^ (-α))]
    exact mul_le_mul_of_nonneg_left (pr_regKernel_bound hα hχ hR _) (hf.1 _)

theorem zsb_reg_integral (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (hf : ZerProbDens (f t)) (hm : Measurable (f t)) (x : Pos) :
    regularisedRieszField α χ R f t x =
      ∫ z : Phase, f t z • regularisedKernel α χ R (x - z.1) := by
  have h := zsb_reg_integrable hα hχ hR hf hm x
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h]
  unfold regularisedRieszField
  congr 1
  funext y
  exact (integral_smul_const _ _).symm

theorem zsb_reg_bound (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (hf : ZerProbDens (f t)) (hm : Measurable (f t)) (x : Pos) :
    ‖regularisedRieszField α χ R f t x‖ ≤ R ^ (-α) := by
  rw [zsb_reg_integral hα hχ hR hf hm x]
  refine (norm_integral_le_of_norm_le (hf.2.1.const_mul (R ^ (-α)))
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (hf.1 _), mul_comm (R ^ (-α))]
    exact mul_le_mul_of_nonneg_left (pr_regKernel_bound hα hχ hR _) (hf.1 _)
  · rw [integral_const_mul, hf.2.2, mul_one]

theorem zsb_reg_force (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (hf : ZerProbDens (f t)) (hm : Measurable (f t)) (z w : Phase) :
    ‖regularisedForceKernel α χ R f t z w‖ ≤ 2 * R ^ (-α) := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (pr_regKernel_bound hα hχ hR _)
    (zsb_reg_bound hα hχ hR hf hm _))

#print axioms zsb_reg_integrable
#print axioms zsb_reg_integral
#print axioms zsb_reg_bound
#print axioms zsb_reg_force

end RieszChaos.ProofsB
