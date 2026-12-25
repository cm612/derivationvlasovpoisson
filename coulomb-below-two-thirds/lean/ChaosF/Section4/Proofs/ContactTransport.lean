module
public import ChaosF.Section4.Proofs.ContactHessian

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Topology Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

noncomputable def contact_factor (γ : Pos → ℝ) (r t : ℝ) (y : Pos) (u : ℝ) (z : Phase) : ℝ :=
  γ z.2 * contact_spatial r t y u z

/-- The velocity Hessian expanded in its four terms. -/
theorem contact_factor_hess (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r t u : ℝ) (y x v e d : Pos) :
    let a := r⁻¹*(t-u)
    let ξ := r⁻¹ • (x+(t-u)•v-y)
    Work.Hg (contact_factor γ r t y) u x v e d =
      γ v*a^2*contactHess cbBetaVec ξ e d +
      cbBetaVec ξ*contactHess γ v e d +
      a*(fderiv ℝ γ v e*fderiv ℝ cbBetaVec ξ d +
        fderiv ℝ γ v d*fderiv ℝ cbBetaVec ξ e) := by
  dsimp only
  let L : Pos →L[ℝ] Pos := (r⁻¹*(t-u)) • ContinuousLinearMap.id ℝ Pos
  let a₀ := r⁻¹ • (x-y)
  let b := fun w => cbBetaVec (a₀+L w)
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := cbBetaVec_smooth.comp (contDiff_const.add L.contDiff)
  have hsp : (fun w => contact_spatial r t y u (x,w)) = b := by
    funext w
    unfold b a₀ contact_spatial
    congr 1
    simp [L,smul_sub,smul_add,mul_smul]
    abel
  have hξ : a₀+L v = r⁻¹ • (x+(t-u)•v-y) := by
    simp [a₀,L,smul_sub,smul_add,mul_smul]; abel
  change contactHess (fun w => γ w*contact_spatial r t y u (x,w)) v e d = _
  have he : (fun w => γ w*contact_spatial r t y u (x,w)) = fun w => γ w*b w := congrArg (fun f : Pos → ℝ => fun w => γ w*f w) hsp
  rw [he,contact_hess_mul γ b hγ hb,contact_hess_affine cbBetaVec cbBetaVec_smooth,
    contact_fderiv_affine cbBetaVec cbBetaVec_smooth,contact_fderiv_affine cbBetaVec cbBetaVec_smooth]
  simp only [b]
  rw [hξ]
  simp [L,map_smul,smul_eq_mul]
  ring

/-- Along a free characteristic the spatial argument at the base
velocity is constant; only the velocity-derivative coefficient changes. -/
theorem contact_spatial_free (r t u h : ℝ) (x v y : Pos) :
    r⁻¹ • ((x+h•v)+(t-(u+h))•v-y) = r⁻¹ • (x+(t-u)•v-y) := by
  congr 1
  have h' : h+(t-(u+h)) = t-u := by ring
  rw [add_assoc,← add_smul,h']

/-- Evaluation in two fixed directions commutes with the time derivative. -/
theorem contact_deriv_eval (H : ℝ → Pos →L[ℝ] Pos →L[ℝ] ℝ)
    (hH : DifferentiableAt ℝ H 0) (e d : Pos) :
    deriv H 0 e d = deriv (fun h => H h e d) 0 := by
  have he : DifferentiableAt ℝ (fun h => H h e) 0 :=
    hH.clm_apply (differentiableAt_const e)
  rw [deriv_clm_apply he (differentiableAt_const d),deriv_clm_apply hH (differentiableAt_const e)]
  simp

/-- The pointwise Hessian along a free flight is a quadratic polynomial
in its remaining flight time. -/
theorem contact_factor_hess_free (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r t u h : ℝ) (y x v e d : Pos) :
    let a := r⁻¹*(t-u)
    let ξ := r⁻¹ • (x+(t-u)•v-y)
    Work.Hg (contact_factor γ r t y) (u+h) (x+h•v) v e d =
      γ v*(a-r⁻¹*h)^2*contactHess cbBetaVec ξ e d +
      cbBetaVec ξ*contactHess γ v e d +
      (a-r⁻¹*h)*(fderiv ℝ γ v e*fderiv ℝ cbBetaVec ξ d +
        fderiv ℝ γ v d*fderiv ℝ cbBetaVec ξ e) := by
  dsimp only
  rw [contact_factor_hess γ hγ,contact_spatial_free]
  ring

theorem contact_factor_hess_path_diff (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r t u : ℝ) (y x v : Pos) :
    DifferentiableAt ℝ (fun h : ℝ => Work.Hg (contact_factor γ r t y) (u+h) (x+h•v) v) 0 := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => contact_factor γ r t y p.1 p.2) :=
    contact_factor_smooth γ hγ r t y
  have hHG : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase =>
      Work.Hg (contact_factor γ r t y) p.1 p.2.1 p.2.2) := contact_Hg_smooth _ hF
  have hPath : ContDiff ℝ (⊤ : ℕ∞) (fun h : ℝ => (u+h,(x+h•v,v))) := by fun_prop
  have hc := (hHG.comp hPath).differentiable (by simp)
  exact hc.differentiableAt

theorem contact_polynomial_deriv (a b c₀ c₁ c₂ : ℝ) :
    deriv (fun h : ℝ => c₀*(a-b*h)^2+c₁+(a-b*h)*c₂) 0 =
      -2*b*a*c₀-b*c₂ := by
  let f : ℝ → ℝ := fun h => a-b*h
  have hf : HasDerivAt f (-b) 0 := by
    unfold f
    convert ((hasDerivAt_id (0:ℝ)).const_mul b).const_sub a using 1 <;> simp
  have h := (((hf.pow 2).const_mul c₀).add (hasDerivAt_const (0:ℝ) c₁)).add (hf.mul_const c₂)
  convert h.deriv using 1 <;> simp [f] <;> ring

/-- Exact transport derivative, including the velocity envelope. -/
theorem contact_factor_DHg (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r t u : ℝ) (y x v e d : Pos) :
    let a := r⁻¹*(t-u)
    let ξ := r⁻¹ • (x+(t-u)•v-y)
    Work.DHg (contact_factor γ r t y) u x v e d =
      -2*r⁻¹*a*γ v*contactHess cbBetaVec ξ e d -
      r⁻¹*(fderiv ℝ γ v e*fderiv ℝ cbBetaVec ξ d +
        fderiv ℝ γ v d*fderiv ℝ cbBetaVec ξ e) := by
  dsimp only
  unfold Work.DHg
  rw [contact_deriv_eval _ (contact_factor_hess_path_diff γ hγ r t u y x v)]
  simp_rw [contact_factor_hess_free γ hγ]
  let a := r⁻¹*(t-u)
  let ξ := r⁻¹ • (x+(t-u)•v-y)
  let c₀ := γ v*contactHess cbBetaVec ξ e d
  let c₁ := cbBetaVec ξ*contactHess γ v e d
  let c₂ := fderiv ℝ γ v e*fderiv ℝ cbBetaVec ξ d +
    fderiv ℝ γ v d*fderiv ℝ cbBetaVec ξ e
  have he : (fun h : ℝ => γ v*(a-r⁻¹*h)^2*contactHess cbBetaVec ξ e d + c₁+(a-r⁻¹*h)*c₂) =
      fun h => c₀*(a-r⁻¹*h)^2+c₁+(a-r⁻¹*h)*c₂ := by funext h; dsimp [c₀]; ring
  change deriv (fun h : ℝ => γ v*(a-r⁻¹*h)^2*contactHess cbBetaVec ξ e d + c₁+(a-r⁻¹*h)*c₂) 0 = _
  rw [he,contact_polynomial_deriv]
  dsimp [c₀,a,ξ,c₂]
  ring

end ChaosF.Proofs
