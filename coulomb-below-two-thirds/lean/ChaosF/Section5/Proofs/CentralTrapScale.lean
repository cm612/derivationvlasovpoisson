module
public import ChaosF.Section5.Proofs.CentralTrapCubic
public import ChaosF.Section5.Proofs.CentralClipConcrete

@[expose] public section
namespace ChaosF.Proofs
open S5

/-- Rescaling the primitive to unit increments preserves the third
derivative bound after removing the factor ell⁻³. -/
theorem central_trap_scale (F : Phase×Phase→ℝ) (hF : ContDiff ℝ 3 F) {ell W : ℝ}
    (hell : 0<ell) (hW : 0≤W)
    (h3 : ∀ x,‖x‖≤2*ell→‖iteratedFDeriv ℝ 3 F x‖≤W/ell^3) :
    let G := fun x : Phase×Phase=>F (ell • x)
    ContDiff ℝ 3 G ∧ (∀ x,‖x‖≤2→‖iteratedFDeriv ℝ 3 G x‖≤W) := by
  intro G
  let L : (Phase×Phase) →L[ℝ] (Phase×Phase) := ell • ContinuousLinearMap.id ℝ _
  have hL (x : Phase×Phase) : L x=ell • x := rfl
  have hLn : ‖L‖≤ell := L.opNorm_le_bound hell.le fun x=>by rw [hL,norm_smul,Real.norm_of_nonneg hell.le]
  have hG : G=F ∘ L := by rfl
  refine ⟨by rw [hG]; exact hF.comp L.contDiff,?_⟩
  intro x hx
  have hx' : ‖L x‖≤2*ell := by
    rw [hL,norm_smul,Real.norm_of_nonneg hell.le,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hx hell.le
  rw [hG,L.iteratedFDeriv_comp_right hF x le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ 3 F (L x)‖*∏ _i : Fin 3,‖L‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (W/ell^3)*ell^3 := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_mul (h3 _ hx') (pow_le_pow_left₀ (norm_nonneg _) hLn 3) (by positivity) (by positivity)
    _ = W := by field_simp

theorem central_trap_normal_eq (χ : ℝ→ℝ) (F : Phase×Phase→ℝ) (hF : ContDiff ℝ 3 F)
    {ell : ℝ} (hell : 0<ell) (a b : Phase) :
    trap χ ell F a b =
      trap χ 1 (fun x : Phase×Phase=>F (ell • x)) (ell⁻¹ • a) (ell⁻¹ • b) := by
  let L : (Phase×Phase) →L[ℝ] (Phase×Phase) := ell • ContinuousLinearMap.id ℝ _
  let G := F ∘ L
  let x : Phase×Phase := (ell⁻¹ • a,ell⁻¹ • b)
  have hL (z : Phase×Phase) : L z=ell • z := rfl
  have hx : L x=(a,b) := by
    rw [hL]; ext <;> simp [x,smul_smul,hell.ne']
  have hder (z : Phase×Phase) : fderiv ℝ G z=(fderiv ℝ F (L z)).comp L :=
    (((hF.differentiable (by norm_num) (L z)).hasFDerivAt).comp z L.hasFDerivAt).fderiv
  have hG : (fun x : Phase×Phase=>F (ell • x))=G := rfl
  rw [hG]
  unfold trap
  have hθ (v : Phase) : theta χ 1 (ell⁻¹ • v)=theta χ ell v := by simp [theta]
  rw [hθ,hθ]
  change _=(1-theta χ ell a)*(1-theta χ ell b)*(G x-G 0-(fderiv ℝ G 0 x+fderiv ℝ G x x)/2)
  rw [hder,hder,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hx,map_zero]
  simp [G,Function.comp_def,hx]

end ChaosF.Proofs
