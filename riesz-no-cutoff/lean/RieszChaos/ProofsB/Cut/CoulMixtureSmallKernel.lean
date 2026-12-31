module

public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.Cut.DiscardScoreMean

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

set_option maxHeartbeats 680000 in
theorem cut_coul_small_kernel_of_slice {α : ℝ} (hα : IsRieszExponent α)
    {f : ℝ → Phase → ℝ} {s : ℝ} (hf : Measurable (f s)) (hnon : ∀ z, 0 ≤ f s z)
    [IsProbabilityMeasure (vlasovMeasure f s)]
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ z, f s z ≤ C*japaneseBracket z^(-(8:ℝ)))
    (hψ : Measurable (velocityScore f s)) {L : ℝ} (hL : ∀ z, ‖velocityScore f s z‖ ≤ L)
    (hcentre : ∀ {G : Pos → Pos}, Measurable G →
      Integrable (fun x : Pos => ‖G x‖ * (1+‖x‖)^(-(4:ℝ))) →
      ∫ z : Phase, ⟪velocityScore f s z,G z.1⟫_ℝ ∂vlasovMeasure f s = 0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (hmean : (∫ x, ∫ y, ⟪velocityScore f s x - velocityScore f s y,
        cut_discard_force α χ R (position x-position y)⟫_ℝ ∂vlasovMeasure f s
      ∂vlasovMeasure f s) = 0) (z w : Phase) :
    separatelyCentredKernel (vlasovMeasure f s)
      (fun x y => χ (‖position x-position y‖/R) * symbolKernel α (velocityScore f) s x y) z w =
      bKernel (linearisedKernel α f) s z w -
        bKernel (regularisedLinearisedKernel α χ R f) s z w := by
  let μ := vlasovMeasure f s
  let J := cut_discard_force α χ R
  let Q := fun x y : Phase => ⟪velocityScore f s x - velocityScore f s y,
    J (position x-position y)⟫_ℝ
  let E := fun x => rieszField α f s x - regularisedRieszField α χ R f s x
  have hJm : Measurable J := cut_discard_force_meas hχ α hR
  have hJodd (y : Pos) : J (-y) = -J y := cut_discard_force_odd α χ R y
  have hJsub (y : Pos) : J y = rieszKernel α y - regularisedKernel α χ R y := by
    unfold J cut_discard_force regularisedKernel
    rw [ite_eq_left hR,sub_smul,one_smul,sub_sub_cancel]
  have hJnorm (y : Pos) : ‖J y‖ ≤ ‖rieszKernel α y‖ := by
    have hc := div_nonneg (norm_nonneg y) hR.le
    change ‖χ (‖y‖/R) • rieszKernel α y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg hc)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one hc)
  have hbare (x : Pos) := cut_slice_riesz_row hα hf hnon hC hF x
  have hJR (x : Pos) : Integrable (fun y : Phase => J (x-position y)) μ := by
    refine ((hbare x).norm).mono'
      ((hJm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (ae_of_all _ fun y => hJnorm (x-position y))
  have hreg (x : Pos) : Integrable (fun y : Phase => regularisedKernel α χ R (x-position y)) μ := by
    refine (integrable_const (R^(-α))).mono'
      (((pr_regKernel_measurable (α := α) hχ hR).comp
        (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (ae_of_all _ fun y => pr_regKernel_bound hα hχ hR (x-position y))
  have hE (x : Pos) : (∫ y : Phase, J (x-position y) ∂μ) = E x := by
    simp_rw [hJsub]
    rw [integral_sub (hbare x) (hreg x)]
    have he₁ := cut_slice_kernel_fubini hf hnon (fun y => rieszKernel α (x-y)) (hbare x)
    have he₂ := cut_slice_kernel_fubini hf hnon
      (fun y => regularisedKernel α χ R (x-y)) (hreg x)
    exact congrArg₂ Sub.sub he₁ he₂
  have hOpp (x : Pos) : (∫ y : Phase, ⟪velocityScore f s y, J (x-position y)⟫_ℝ ∂μ) = 0 := by
    let G := fun y => J (x-y)
    have hGm : Measurable G := hJm.comp (measurable_const.sub measurable_id)
    refine hcentre hGm ?_
    refine (pr_kernel_weight_integrable hα x).mono'
      (hGm.norm.mul ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    have hle : ‖G y‖ ≤ ‖rieszKernel α (y-x)‖ := by
      dsimp [G]
      rw [show x-y = -(y-x) by abel, hJodd, norm_neg]
      exact hJnorm _
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
  have hOppI (x : Pos) :
      Integrable (fun y : Phase => ⟪velocityScore f s y,J (x-position y)⟫_ℝ) μ := by
    refine ((hJR x).norm.const_mul L).mono'
      ((hψ.inner (hJm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hL y) (norm_nonneg _))
  have hRow (x : Phase) : (∫ y : Phase, Q x y ∂μ) = ⟪velocityScore f s x,E (position x)⟫_ℝ := by
    simp only [Q,inner_sub_left]
    rw [integral_sub ((hJR (position x)).const_inner _) (hOppI (position x)),
      hOpp, sub_zero, integral_inner (hJR (position x)),hE]
  have hSym (x y : Phase) : Q x y = Q y x := by
    dsimp [Q]
    rw [show position y-position x = -(position x-position y) by abel,hJodd,
      show velocityScore f s y - velocityScore f s x = -(velocityScore f s x - velocityScore f s y) by abel,
      inner_neg_left,inner_neg_right,neg_neg]
  have hCol (y : Phase) : (∫ x : Phase, Q x y ∂μ) = ⟪velocityScore f s y,E (position y)⟫_ℝ := by
    have h : (∫ x : Phase, Q x y ∂μ) = ∫ x : Phase, Q y x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => hSym x y)
    rw [h,hRow]
  have heq : (fun x y => χ (‖position x-position y‖/R) * symbolKernel α (velocityScore f) s x y) = Q := by
    funext x y
    exact (real_inner_smul_right _ _ _).symm
  rw [heq]
  change Q z w - (∫ y, Q z y ∂μ) - (∫ x, Q x w ∂μ) + (∫ x, ∫ y, Q x y ∂μ ∂μ) = _

  rw [hRow z,hCol w,hmean,add_zero]
  simp only [Q,E,hJsub,inner_sub_right,inner_sub_left]
  unfold bKernel symmetrisedKernel transposedKernel linearisedKernel linearisedForceKernel
    regularisedLinearisedKernel regularisedForceKernel
  have hregneg (x : Pos) : regularisedKernel α χ R (-x) = -regularisedKernel α χ R x := by
    unfold regularisedKernel
    simp [hR,rieszKernel_neg,smul_neg]
  rw [show position w-position z = -(position z-position w) by abel, rieszKernel_neg,
    hregneg]
  simp only [inner_sub_right,inner_neg_right]
  ring

end RieszChaos.ProofsB
