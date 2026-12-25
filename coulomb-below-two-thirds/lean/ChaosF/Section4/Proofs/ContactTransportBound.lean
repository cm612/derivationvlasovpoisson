module
public import ChaosF.Section4.Proofs.ContactTransport

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem cbBetaVec_fderiv_bound (x : Pos) : ‖fderiv ℝ cbBetaVec x‖ ≤ 6*cbBetaVec x := by
  have h := cbBetaVec_affine (ContinuousLinearMap.id ℝ Pos) 0 1 (by omega) x
  simp at h
  exact h

theorem cbBetaVec_hess_bound (x : Pos) : ‖contactHess cbBetaVec x‖ ≤ 36*cbBetaVec x := by
  have h := cbBetaVec_affine (ContinuousLinearMap.id ℝ Pos) 0 2 (by omega) x
  simp at h
  unfold contactHess
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  norm_num at h ⊢; exact h

/-- Pointwise directional bound from the operator norm of the Hessian. -/
theorem contact_hess_apply_bound (f : Pos → ℝ) (x e d : Pos) :
    |contactHess f x e d| ≤ ‖contactHess f x‖*‖e‖*‖d‖ := by
  rw [← Real.norm_eq_abs]
  exact ((contactHess f x e).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right ((contactHess f x).le_opNorm e) (norm_nonneg d))

theorem contact_factor_DHg_bound (γ : Pos → ℝ) (A : ℝ) (hA : 0≤A)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγ0 : ∀ v,0≤γ v)
    (hγ' : ∀ v, ‖fderiv ℝ γ v‖ ≤ A*γ v)
    (r t u : ℝ) (y x v : Pos) :
    ‖Work.DHg (contact_factor γ r t y) u x v‖ ≤
      (72* |r⁻¹| * |r⁻¹*(t-u)|+12* |r⁻¹| *A)*contact_factor γ r t y u (x,v) := by
  let a := r⁻¹*(t-u)
  let ξ := r⁻¹ • (x+(t-u)•v-y)
  have heF : contact_factor γ r t y u (x,v) = γ v*cbBetaVec ξ := rfl
  rw [heF]
  have hc : 0 ≤ (72* |r⁻¹| * |a|+12* |r⁻¹| *A)*(γ v*cbBetaVec ξ) := by
    positivity [hγ0 v,(cbBetaVec_pos ξ).le]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro e
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg e))
  intro d
  rw [Real.norm_eq_abs,contact_factor_DHg γ hγ]
  change |-2*r⁻¹*a*γ v*contactHess cbBetaVec ξ e d -
    r⁻¹*((fderiv ℝ γ v) e*(fderiv ℝ cbBetaVec ξ) d +
      (fderiv ℝ γ v) d*(fderiv ℝ cbBetaVec ξ) e)| ≤ _
  have hb (w : Pos) : |(fderiv ℝ cbBetaVec ξ) w| ≤ (6*cbBetaVec ξ)*‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ cbBetaVec ξ).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (cbBetaVec_fderiv_bound ξ) (norm_nonneg w))
  have hg (w : Pos) : |(fderiv ℝ γ v) w| ≤ (A*γ v)*‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ γ v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hγ' v) (norm_nonneg w))
  have hh : |contactHess cbBetaVec ξ e d| ≤ (36*cbBetaVec ξ)*‖e‖*‖d‖ :=
    (contact_hess_apply_bound cbBetaVec ξ e d).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cbBetaVec_hess_bound ξ) (norm_nonneg e)) (norm_nonneg d))
  have hcross : |(fderiv ℝ γ v) e*(fderiv ℝ cbBetaVec ξ) d +
      (fderiv ℝ γ v) d*(fderiv ℝ cbBetaVec ξ) e| ≤
        ((A*γ v)*‖e‖)*((6*cbBetaVec ξ)*‖d‖)+((A*γ v)*‖d‖)*((6*cbBetaVec ξ)*‖e‖) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hg e) (hb d) (abs_nonneg _) (by positivity [hγ0 v]))
      (mul_le_mul (hg d) (hb e) (abs_nonneg _) (by positivity [hγ0 v]))
  calc
    _ ≤ |-2*r⁻¹*a*γ v*contactHess cbBetaVec ξ e d| +
      |r⁻¹*((fderiv ℝ γ v) e*(fderiv ℝ cbBetaVec ξ) d +
        (fderiv ℝ γ v) d*(fderiv ℝ cbBetaVec ξ) e)| := abs_sub _ _
    _ ≤ 2* |r⁻¹| * |a| *γ v*((36*cbBetaVec ξ)*‖e‖*‖d‖)+
      |r⁻¹| *(((A*γ v)*‖e‖)*((6*cbBetaVec ξ)*‖d‖)+((A*γ v)*‖d‖)*((6*cbBetaVec ξ)*‖e‖)) := by
      simp only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (hγ0 v)]
      exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity [hγ0 v]))
        (mul_le_mul_of_nonneg_left hcross (abs_nonneg _))
    _ = _ := by dsimp only [a]; ring
end ChaosF.Proofs
