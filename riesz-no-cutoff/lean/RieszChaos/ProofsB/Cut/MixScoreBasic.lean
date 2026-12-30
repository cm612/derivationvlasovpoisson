module

public import RieszChaos.ProofsB.Cut.MovingScore

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped InnerProductSpace

theorem cut_mix_dual_bound (M : Phase →L[ℝ] ℝ) : ‖cut_velocity_dual M‖ ≤ ‖M‖ := by
  unfold cut_velocity_dual
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos))

theorem cut_mix_score_from_ratios {f : ℝ → Phase → ℝ} {t : ℝ}
    (hcd : ContDiff ℝ 2 (f t)) (hpos : ∀ z, 0 < f t z) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C * f t z)
    (h₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C * f t z) :
    (∀ z, ‖velocityScore f t z‖ ≤ C) ∧
    ∀ z w, ‖velocityScore f t z - velocityScore f t w‖ ≤ (C+C^2)*‖z-w‖ := by
  let L := fun z : Phase => (f t z)⁻¹ • fderiv ℝ (f t) z
  have hdiff₀ : Differentiable ℝ (f t) := hcd.differentiable (by norm_num)
  have hdiff₁ : Differentiable ℝ (fderiv ℝ (f t)) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he (z : Phase) : velocityScore f t z = cut_velocity_dual (L z) := by
    rw [cut_moving_score_eq t z (hpos z) hdiff₀]
    unfold L cut_velocity_dual
    rw [ContinuousLinearMap.smul_comp,map_smul]
  have hL (z : Phase) : ‖L z‖ ≤ C := by
    unfold L
    have hp := hpos z
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    calc
      _ ≤ (f t z)⁻¹ * (C * f t z) := mul_le_mul_of_nonneg_left (h₁ z) (by positivity)
      _ = C := by field_simp
  refine ⟨fun z => ?_,fun z w => ?_⟩
  · rw [he]
    exact (cut_mix_dual_bound _).trans (hL z)
  · have hLd (y : Phase) : HasFDerivAt L
        ((f t y)⁻¹ • fderiv ℝ (fderiv ℝ (f t)) y +
          ((-(f t y ^ 2)⁻¹) • fderiv ℝ (f t) y).smulRight (fderiv ℝ (f t) y)) y := by
      have hinv : HasFDerivAt (fun w => (f t w)⁻¹)
          ((-(f t y ^ 2)⁻¹) • fderiv ℝ (f t) y) y :=
        (hasDerivAt_inv (hpos y).ne').comp_hasFDerivAt y (hdiff₀ y).hasFDerivAt
      exact hinv.smul (hdiff₁ y).hasFDerivAt
    have hdiff (y : Phase) : DifferentiableAt ℝ L y := (hLd y).differentiableAt
    have hBound (y : Phase) : ‖fderiv ℝ L y‖ ≤ C+C^2 := by
      rw [(hLd y).fderiv]
      have hp := hpos y
      have hDy : ‖fderiv ℝ (fderiv ℝ (f t)) y‖ ≤ C * f t y := by
        rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
        exact h₂ y
      let A := (f t y)⁻¹ • fderiv ℝ (fderiv ℝ (f t)) y
      let B := ((-(f t y ^ 2)⁻¹) • fderiv ℝ (f t) y).smulRight (fderiv ℝ (f t) y)
      refine (norm_add_le A B).trans (add_le_add ?_ ?_)
      · dsimp [A]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
        calc
          _ ≤ (f t y)⁻¹*(C*f t y) := mul_le_mul_of_nonneg_left hDy (by positivity)
          _ = C := by field_simp
      · dsimp [B]
        rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,norm_neg,
          Real.norm_of_nonneg (by positivity)]
        calc
          _ ≤ (f t y ^ 2)⁻¹*(C*f t y)*(C*f t y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h₁ y) (by positivity)) (h₁ y)
              (norm_nonneg _) (by positivity)
          _ = C^2 := by field_simp
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (f := L) (s := univ)
      (fun y _ => hdiff y) (fun y _ => hBound y) convex_univ (mem_univ w) (mem_univ z)
    rw [he z,he w]
    have hsub : cut_velocity_dual (L z) - cut_velocity_dual (L w) =
        cut_velocity_dual (L z-L w) := by
      unfold cut_velocity_dual
      rw [← map_sub,← ContinuousLinearMap.sub_comp]
    exact ((congrArg norm hsub).trans_le (cut_mix_dual_bound _)).trans hlip

end RieszChaos.ProofsB
