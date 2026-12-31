module

public import RieszChaos.ProofsB.Cut.DiscardForceMoment

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

set_option maxHeartbeats 650000 in
/-- For an ordinary score, separate centering of the near force is
exactly the difference of the bare and regularised physical kernels. -/
theorem cut_coul_small_kernel {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : C2Profile α T f)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (z w : Phase) :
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
  have hJR (x : Pos) : Integrable (fun y : Phase => J (x-position y)) μ := by
    unfold μ
    rw [pr_vlasov_integrable hf hs]
    refine (pr_riesz_integrable hf hs x).norm.mono'
      (((hf.contDiff_two s hs).continuous.measurable).smul
        (hJm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hJnorm _) (norm_nonneg _)
  have hE (x : Pos) : (∫ y : Phase, J (x-position y) ∂μ) = E x := by
    unfold μ
    rw [pr_vlasov_integral hf hs]
    simp_rw [hJsub,smul_sub]
    change (∫ z : Phase, f s z • rieszKernel α (x - z.1) -
      f s z • regularisedKernel α χ R (x-z.1)) = _
    rw [integral_sub (pr_riesz_integrable hf hs x)
        (pr_bounded_integrable hf hs (pr_regKernel_measurable (α := α) hχ hR)
          (pr_regKernel_bound hα hχ hR) x),
      pr_riesz_fubini hf hs x,
      pr_fubini_bounded hf hs (pr_regKernel_measurable (α := α) hχ hR)
        (pr_regKernel_bound hα hχ hR) x]
    rfl
  have hOpp (x : Pos) : (∫ y : Phase, ⟪velocityScore f s y, J (x-position y)⟫_ℝ ∂μ) = 0 := by
    let G := fun y => J (x-y)
    have hGm : Measurable G := hJm.comp (measurable_const.sub measurable_id)
    refine pr_velocity_centring hf hs hGm ?_
    refine (pr_kernel_weight_integrable hα x).mono'
      (hGm.norm.mul ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    have hle : ‖G y‖ ≤ ‖rieszKernel α (y-x)‖ := by
      dsimp [G]
      rw [show x-y = -(y-x) by abel, hJodd, norm_neg]
      exact hJnorm _
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
  have hOppI (x : Pos) : Integrable (fun y : Phase => ⟪velocityScore f s y, J (x-position y)⟫_ℝ) μ := by
    obtain ⟨C,hC,hC'⟩ := hf.score_boundedLipschitz.bounded
    have hψ : Continuous (velocityScore f s) := by
      have hLip := hf.score_boundedLipschitz.lipschitz
      obtain ⟨L,hL,hL'⟩ := hLip
      have hL'' : LipschitzWith (Real.toNNReal (2*L)) (velocityScore f s) := by
        rw [lipschitzWith_iff_norm_sub_le]
        intro y y'
        rw [Real.coe_toNNReal _ (by positivity)]
        refine (hL' s hs y y').trans ?_
        have hd : phaseDist y y' ≤ 2 * ‖y-y'‖ := by
          unfold phaseDist
          rw [← sq_le_sq₀ (show 0 ≤ phaseNorm (y-y') from Real.sqrt_nonneg _) (by positivity),phaseNorm_sq]
          change ‖(y-y').1‖^2 + ‖(y-y').2‖^2 ≤ (2*‖y-y'‖)^2
          have h1 := pow_le_pow_left₀ (norm_nonneg (y-y').1) (norm_fst_le (y-y')) 2
          have h2 := pow_le_pow_left₀ (norm_nonneg (y-y').2) (norm_snd_le (y-y')) 2
          nlinarith [sq_nonneg ‖y-y'‖]
        linarith [mul_le_mul_of_nonneg_left hd hL]
      exact hL''.continuous
    refine ((hJR x).norm.const_mul C).mono'
      ((hψ.measurable.inner (hJm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC' s hs y) (norm_nonneg _))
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
  have hMean : (∫ x : Phase, ⟪velocityScore f s x,E (position x)⟫_ℝ ∂μ) = 0 := by
    have hEm : Measurable E := (pr_field_measurable hf hs).sub
      (pr_kernel_field_measurable hf hs (pr_regKernel_measurable (α := α) hχ hR))
    obtain ⟨C,hC,hCb⟩ := pr_field_bounded hf
    exact pr_velocity_centring hf hs hEm (pr_bounded_weight_integrable hEm (M := C+R^(-α))
      (fun y => (norm_sub_le _ _).trans (add_le_add (hCb s hs y)
        (pr_kernel_field_bound hf hs (pr_regKernel_bound hα hχ hR) y))))
  have heq : (fun x y => χ (‖position x-position y‖/R) * symbolKernel α (velocityScore f) s x y) = Q := by
    funext x y
    exact (real_inner_smul_right _ _ _).symm
  rw [heq]
  change Q z w - (∫ y, Q z y ∂μ) - (∫ x, Q x w ∂μ) + (∫ x, ∫ y, Q x y ∂μ ∂μ) = _
  have hmean : (∫ x, ∫ y, Q x y ∂μ ∂μ) = 0 :=
    (integral_congr_ae (Filter.Eventually.of_forall hRow)).trans hMean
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
