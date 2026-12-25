module
public import ChaosF.Section4.Proofs.ContactTransportBound
public import ChaosF.Section4.Proofs.ContactBalance

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_factor_Ag (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r t u : ℝ) (y x v d : Pos) :
    let a := r⁻¹*(t-u)
    let ξ := r⁻¹ • (x+(t-u)•v-y)
    Work.Ag (contact_factor γ r t y) u x v d =
      γ v*a*(fderiv ℝ cbBetaVec ξ) d + cbBetaVec ξ*(fderiv ℝ γ v) d := by
  dsimp only
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun w => contact_spatial r t y u (x,w)) := by
    unfold contact_spatial
    exact cbBetaVec_smooth.comp (by fun_prop)
  unfold Work.Ag contact_factor
  rw [fderiv_fun_mul ((hγ.differentiable (by simp)) _) ((hb.differentiable (by simp)) _)]
  simp only [contact_spatial,smul_eq_mul]
  have he := contact_spatial_Ag r t u y x v d
  unfold Work.Ag contact_spatial at he
  simp [map_smul,smul_eq_mul] at he
  simp [he,smul_eq_mul]
  ring

/-- The spatial derivative of the velocity gradient, in two directions. -/
theorem contact_factor_XAg (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r t u : ℝ) (y x v e d : Pos) :
    let a := r⁻¹*(t-u)
    let ξ := r⁻¹ • (x+(t-u)•v-y)
    fderiv ℝ (fun x => Work.Ag (contact_factor γ r t y) u x v) x e d =
      γ v*a*r⁻¹*contactHess cbBetaVec ξ e d +
      r⁻¹*(fderiv ℝ cbBetaVec ξ) e*(fderiv ℝ γ v) d := by
  dsimp only
  let a := r⁻¹*(t-u)
  let L : Pos →L[ℝ] Pos := r⁻¹ • ContinuousLinearMap.id ℝ Pos
  let b := r⁻¹ • ((t-u)•v-y)
  have hx (x : Pos) : b+L x = r⁻¹ • (x+(t-u)•v-y) := by simp [b,L,smul_add,smul_sub]; abel
  have hAg : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × Phase => Work.Ag (contact_factor γ r t y) z.1 z.2.1 z.2.2) :=
    contact_Ag_smooth _ (contact_factor_smooth γ hγ r t y)
  have hc : DifferentiableAt ℝ (fun x => Work.Ag (contact_factor γ r t y) u x v) x :=
    ((hAg.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => (u,(x,v))) by fun_prop)).differentiable (by simp)).differentiableAt
  have he : fderiv ℝ (fun x => Work.Ag (contact_factor γ r t y) u x v) x e d =
      fderiv ℝ (fun x => Work.Ag (contact_factor γ r t y) u x v d) x e := by
    rw [fderiv_clm_apply hc (differentiableAt_const d)]
    simp [ContinuousLinearMap.flip_apply]
  rw [he]
  let f : Pos → ℝ := fun z => fderiv ℝ cbBetaVec z d
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (cbBetaVec_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hfun : (fun x => Work.Ag (contact_factor γ r t y) u x v d) =
      fun x => (γ v*a)*f (b+L x) + cbBetaVec (b+L x)*(fderiv ℝ γ v) d := by
    funext z
    rw [contact_factor_Ag γ hγ,hx]
  rw [hfun]
  have hf' : DifferentiableAt ℝ (fun z => f (b+L z)) x :=
    ((hf.comp (contDiff_const.add L.contDiff)).differentiable (by simp)).differentiableAt
  have hb' : DifferentiableAt ℝ (fun z => cbBetaVec (b+L z)) x :=
    ((cbBetaVec_smooth.comp (contDiff_const.add L.contDiff)).differentiable (by simp)).differentiableAt
  have h1 := ((hf'.hasFDerivAt.const_mul (γ v*a)).add (hb'.hasFDerivAt.mul_const ((fderiv ℝ γ v) d))).fderiv
  change fderiv ℝ (fun z => γ v*a*f (b+L z)+cbBetaVec (b+L z)*(fderiv ℝ γ v) d) x =
      (γ v*a) • fderiv ℝ (fun z => f (b+L z)) x + ((fderiv ℝ γ v) d) • fderiv ℝ (fun z => cbBetaVec (b+L z)) x at h1
  rw [h1]
  have hfaff := contact_fderiv_affine f hf L b x e
  have hbaff := contact_fderiv_affine cbBetaVec cbBetaVec_smooth L b x e
  have hdir := contact_hess_direction cbBetaVec cbBetaVec_smooth (b+L x) (L e) d
  change (γ v*a)*(fderiv ℝ (fun z => f (b+L z)) x) e +
    (fderiv ℝ γ v) d*(fderiv ℝ (fun z => cbBetaVec (b+L z)) x) e = _
  change contactHess cbBetaVec (b+L x) (L e) d = (fderiv ℝ f (b+L x)) (L e) at hdir
  rw [hfaff,hbaff,← hdir,hx]
  simp [L,smul_eq_mul]
  dsimp [a]
  ring

theorem contact_factor_XAg_bound (γ : Pos → ℝ) (A : ℝ) (hA : 0≤A)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγ0 : ∀ v,0≤γ v)
    (hγ' : ∀ v, ‖fderiv ℝ γ v‖≤A*γ v)
    (r t u : ℝ) (y x v : Pos) :
    ‖fderiv ℝ (fun x => Work.Ag (contact_factor γ r t y) u x v) x‖ ≤
      (36* |r⁻¹*(t-u)| + 6*A)* |r⁻¹| *contact_factor γ r t y u (x,v) := by
  let a := r⁻¹*(t-u)
  let ξ := r⁻¹ • (x+(t-u)•v-y)
  have heF : contact_factor γ r t y u (x,v) = γ v*cbBetaVec ξ := rfl
  rw [heF]
  have hc : 0≤ (36* |a|+6*A)* |r⁻¹| *(γ v*cbBetaVec ξ) := by
    positivity [hγ0 v,(cbBetaVec_pos ξ).le]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro e
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg e))
  intro d
  rw [Real.norm_eq_abs,contact_factor_XAg γ hγ]
  change |γ v*a*r⁻¹*contactHess cbBetaVec ξ e d +
      r⁻¹*(fderiv ℝ cbBetaVec ξ) e*(fderiv ℝ γ v) d| ≤ _
  have hb : |(fderiv ℝ cbBetaVec ξ) e| ≤ (6*cbBetaVec ξ)*‖e‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ cbBetaVec ξ).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (cbBetaVec_fderiv_bound ξ) (norm_nonneg e))
  have hg : |(fderiv ℝ γ v) d| ≤ (A*γ v)*‖d‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ γ v).le_opNorm d).trans (mul_le_mul_of_nonneg_right (hγ' v) (norm_nonneg d))
  have hh : |contactHess cbBetaVec ξ e d| ≤ (36*cbBetaVec ξ)*‖e‖*‖d‖ :=
    (contact_hess_apply_bound cbBetaVec ξ e d).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cbBetaVec_hess_bound ξ) (norm_nonneg e)) (norm_nonneg d))
  calc
    _ ≤ |γ v*a*r⁻¹*contactHess cbBetaVec ξ e d| +
      |r⁻¹*(fderiv ℝ cbBetaVec ξ) e*(fderiv ℝ γ v) d| := abs_add_le _ _
    _ ≤ γ v* |a| * |r⁻¹| *((36*cbBetaVec ξ)*‖e‖*‖d‖)+
      |r⁻¹| *((6*cbBetaVec ξ)*‖e‖)*((A*γ v)*‖d‖) := by
      simp only [abs_mul,abs_of_nonneg (hγ0 v)]
      exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity [hγ0 v]))
        (mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hg (abs_nonneg _) (by positivity [cbBetaVec_pos ξ]))
    _ = _ := by dsimp only [a]; ring

end ChaosF.Proofs
