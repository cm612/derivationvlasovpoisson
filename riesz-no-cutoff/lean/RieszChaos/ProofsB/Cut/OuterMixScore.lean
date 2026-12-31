module

public import RieszChaos.ProofsB.Cut.MixScoreBasic

@[expose] public section
namespace RieszChaos.ProofsB

open Set

noncomputable def cut_outer_soft_score (c : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  (f t z / (f t z + c)) • velocityScore f t z

theorem cut_outer_soft_score_eq {f : ℝ → Phase → ℝ} {t c : ℝ} (hc : 0 < c)
    (hd : Differentiable ℝ (f t)) (hp : ∀ z, 0 < f t z) (z : Phase) :
    cut_outer_soft_score c f t z = velocityScore (fun t z => f t z+c) t z := by
  let F (t : ℝ) (z : Phase) := f t z+c
  have hF : Differentiable ℝ (F t) := hd.add_const c
  have hFp : 0 < F t z := add_pos (hp z) hc
  unfold cut_outer_soft_score
  rw [cut_moving_score_eq t z (hp z) hd,show velocityScore (fun t z => f t z+c) t z =
    velocityScore F t z from rfl,cut_moving_score_eq t z hFp hF,smul_smul]
  change (f t z / (f t z+c) * (f t z)⁻¹) • _ =
    (f t z+c)⁻¹ • cut_velocity_dual (fderiv ℝ (fun y => f t y+c) z)
  rw [fderiv_add_const,div_mul_eq_mul_div, mul_inv_cancel₀ (hp z).ne',one_div]

set_option maxHeartbeats 580000 in
theorem cut_outer_soft_score_bounds {f : ℝ → Phase → ℝ} {t c lam A : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hA : 0 ≤ A)
    (hcd : ContDiff ℝ 2 (f t)) (hpos : ∀ z, 0 < f t z)
    (h₁ : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ A * (f t z)^(1-lam))
    (h₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ A * (f t z)^(1-lam)) :
    let a := cut_outer_soft_score c f t
    ContDiff ℝ 1 a ∧ ∀ z, ‖a z‖ ≤ (A+A^2) * c^(-(2*lam)) ∧
      ‖fderiv ℝ a z‖ ≤ (A+A^2)*c^(-(2*lam)) := by
  intro a
  let F (t : ℝ) (z : Phase) := f t z+c
  have hFcd : ContDiff ℝ 2 (F t) := hcd.add contDiff_const
  have hFp (z : Phase) : 0 < F t z := add_pos (hpos z) hc
  let C := A*c^(-lam)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hratio (z : Phase) : (f t z)^(1-lam) ≤ c^(-lam) * F t z := by
    have hFx : f t z ≤ F t z := le_add_of_nonneg_right hc.le
    have hcF : c ≤ F t z := le_add_of_nonneg_left (hpos z).le
    refine (Real.rpow_le_rpow (hpos z).le hFx (sub_nonneg.mpr hlam₁)).trans ?_
    rw [show 1-lam = -lam+1 by ring,Real.rpow_add (hFp z),Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc hcF (by linarith)) (hFp z).le
  have hF₁ (z : Phase) : ‖fderiv ℝ (F t) z‖ ≤ C * F t z := by
    unfold F
    rw [fderiv_add_const]
    exact (h₁ z).trans ((mul_le_mul_of_nonneg_left (hratio z) hA).trans_eq (by ring))
  have hF₂ (z : Phase) : ‖iteratedFDeriv ℝ 2 (F t) z‖ ≤ C * F t z := by
    unfold F
    rw [iteratedFDeriv_add_const (by norm_num)]
    exact (h₂ z).trans ((mul_le_mul_of_nonneg_left (hratio z) hA).trans_eq (by ring))
  have he : a = velocityScore F t :=
    funext (cut_outer_soft_score_eq hc (hcd.differentiable (by norm_num)) hpos)
  have hb := cut_mix_score_from_ratios hFcd hFp hC hF₁ hF₂
  have hLip : LipschitzWith ⟨C+C^2,by positivity⟩ (velocityScore F t) :=
    LipschitzWith.of_dist_le_mul (fun z w => by
      change dist (velocityScore F t z) (velocityScore F t w) ≤ (C+C^2)*dist z w
      simpa only [dist_eq_norm] using hb.2 z w)
  have hpower : C+C^2 ≤ (A+A^2)*c^(-(2*lam)) := by
    have hmono : c^(-lam) ≤ c^(-(2*lam)) :=
      Real.rpow_le_rpow_of_exponent_ge hc hc₁ (by linarith)
    have hpow : (c^(-lam))^2 = c^(-(2*lam)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      congr 1
      norm_num
      ring
    dsimp [C]
    rw [mul_pow,hpow,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hmono hA) le_rfl
  have hD : ContDiff ℝ 1 (fun z => cut_velocity_dual (fderiv ℝ (F t) z)) := by
    unfold cut_velocity_dual
    exact (InnerProductSpace.toDual ℝ Pos).symm.contDiff.comp
      ((hFcd.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const)
  have hInv : ContDiff ℝ 1 (fun z => (F t z)⁻¹) :=
    (hFcd.of_le (by norm_num)).inv (fun z => (hFp z).ne')
  have hd : ContDiff ℝ 1 (velocityScore F t) := by
    have heq : velocityScore F t = _ := funext (fun z => cut_moving_score_eq t z (hFp z) (hFcd.differentiable (by norm_num)))
    rw [heq]
    exact hInv.smul hD
  rw [he]
  exact ⟨hd,fun z => ⟨(hb.1 z).trans ((le_add_of_nonneg_right (sq_nonneg C)).trans hpower),
    (norm_fderiv_le_of_lipschitz ℝ hLip).trans hpower⟩⟩

end RieszChaos.ProofsB
