module
public import ChaosF.Section7.Proofs.SignedIncrUniformCore
public import ChaosF.Section7.Proofs.SignedIncrProjectKernel

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal RealInnerProductSpace

/-- Scaling the annular correction preserves the inverse-cubic
derivative factor and its exact cutoff support. -/
theorem signed_incr_core_sub_deriv_scale (Cf C₀ : ℝ) (hCf : 0 ≤ Cf) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ ζ₀ : ℝ → ℝ), Cutoff ζ → Cutoff ζ₀ →
    CutoffBound Cf ζ → CutoffBound C₀ ζ₀ → ∀ ε>0, ∀ x : Pos, x ≠ 0 →
    ‖fderiv ℝ (fun y => coreForce ζ ε y-coreForce ζ₀ ε y) x‖ ≤ C/ε^3 ∧
    (ε<‖x‖ → fderiv ℝ (fun y => coreForce ζ ε y-coreForce ζ₀ ε y) x=0) := by
  obtain ⟨C,hC,hC'⟩ := signed_incr_unit_core_sub_deriv Cf C₀ hCf hC₀
  refine ⟨C,hC,?_⟩
  intro ζ ζ₀ hζ hζ₀ hζb hζ₀b ε hε x hx
  let S : Pos →L[ℝ] Pos := ε⁻¹ • ContinuousLinearMap.id ℝ Pos
  let y := S x
  let G := fun u => coreForce ζ 1 u-coreForce ζ₀ 1 u
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have hYn : ‖y‖=‖x‖/ε := by
    change ‖ε⁻¹ • x‖=_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
  have hSn : ‖S‖ ≤ ε⁻¹ := by
    unfold S
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hG : DifferentiableAt ℝ G y :=
    ((restore_core_contDiffAt hζ one_pos hy).differentiableAt (by simp)).sub
      ((restore_core_contDiffAt hζ₀ one_pos hy).differentiableAt (by simp))
  have hd : HasFDerivAt (fun u => coreForce ζ ε u-coreForce ζ₀ ε u)
      (ε^(-(2:ℝ)) • ((fderiv ℝ G y).comp S)) x := by
    have hh := (hG.hasFDerivAt.comp x S.hasFDerivAt).const_smul (ε^(-(2:ℝ)))
    convert hh using 1
    funext u
    dsimp only [Function.comp_apply,G]
    rw [restore_core_scaling ζ hε u,restore_core_scaling ζ₀ hε u]
    change _=ε^(-(2:ℝ)) • (coreForce ζ 1 (ε⁻¹ • u)-coreForce ζ₀ 1 (ε⁻¹ • u))
    rw [smul_sub]
  have hG' := hC' ζ ζ₀ hζ hζ₀ hζb hζ₀b y
  rw [hd.fderiv]
  constructor
  · rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
    calc
      _ ≤ ε^(-(2:ℝ))*(‖fderiv ℝ G y‖*‖S‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ ε^(-(2:ℝ))*(C*ε⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hG'.1 hSn (norm_nonneg _) hC) (by positivity)
      _ = _ := by rw [Real.rpow_neg hε.le,Real.rpow_two]; field_simp [hε.ne']
  · intro hh
    have hy' : 1<‖y‖ := by rw [hYn,lt_div_iff₀ hε,one_mul]; exact hh
    have he : fderiv ℝ G y=0 := hG'.2 hy' 
    rw [he,ContinuousLinearMap.zero_comp]
    exact (smul_zero (ε^(-(2:ℝ))) : _ • (0 : Pos →L[ℝ] Pos)=0)

/-- The projected envelope is uniform in the supplied cutoff profile
when its derivative bound is fixed. -/
theorem signed_incr_project_kernel_uniform (Bs : ℕ → ℝ) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0<K ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → CutoffBound Cf ζ →
    ∀ ε ρ : ℝ, 0<ε → ε ≤ ρ →
    ∀ D : Pos → Pos, ContDiff ℝ (⊤ : ℕ∞) D →
    (∀ x, ‖fderiv ℝ D x‖ ≤ Bs 1*((ρ+‖x‖)^3)⁻¹) →
    ∀ (e x : Pos), ‖e‖=1 →
    ENNReal.ofReal ‖fderiv ℝ (fun y => coreForce ζ ε y-D y) x‖ ≤ 
      ENNReal.ofReal (K/ε^3)*signedIncrProjProfile (inner ℝ e x/ε) := by
  obtain ⟨ζ₀,hζ₀⟩ := ChaosF.exists_cutoff
  obtain ⟨C₀,hC₀,hC₀b⟩ := hζ₀.exists_bound
  obtain ⟨A,hA,hA'⟩ := signed_incr_project_kernel Bs hζ₀
  obtain ⟨B,hB,hB'⟩ := signed_incr_core_sub_deriv_scale Cf C₀ hCf hC₀.le
  refine ⟨A+B,by linarith,?_⟩
  intro ζ hζ hζb ε ρ hε hρ D hD hBd e x he
  let v := inner ℝ e x/ε
  let f := fun y => coreForce ζ ε y-D y
  let f₀ := fun y => coreForce ζ₀ ε y-D y
  let g := fun y => coreForce ζ ε y-coreForce ζ₀ ε y
  change ENNReal.ofReal ‖fderiv ℝ f x‖ ≤ ENNReal.ofReal ((A+B)/ε^3)*signedIncrProjProfile v
  by_cases hv : v=0
  · rw [signedIncrProjProfile,if_pos hv,ENNReal.mul_top
      ((ENNReal.ofReal_pos.mpr (by positivity : 0<(A+B)/ε^3)).ne')]
    exact le_top
  have hx : x ≠ 0 := fun h => hv (by simp [v,h])
  have hfd (a : ℝ → ℝ) (ha : Cutoff a) : DifferentiableAt ℝ (coreForce a ε) x :=
    (restore_core_contDiffAt ha hε hx).differentiableAt (by simp)
  have hv₀ : |v| ≤ ‖x‖/ε := by
    unfold v
    rw [abs_div,abs_of_pos hε]
    exact div_le_div_of_nonneg_right (by simpa only [he,one_mul] using abs_real_inner_le_norm e x) hε.le
  have hg := hB' ζ ζ₀ hζ hζ₀ hζb hC₀b ε hε x hx
  have hg' : ENNReal.ofReal ‖fderiv ℝ g x‖ ≤ ENNReal.ofReal (B/ε^3)*signedIncrProjProfile v := by
    by_cases hv₁ : |v| ≤ 1
    · have hH : 1 ≤ |v|^(-sigmaStar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (abs_pos.mpr hv) hv₁ (by norm_num [sigmaStar,eta])
      rw [signed_incr_proj_profile_abs hv,if_pos hv₁,←ENNReal.ofReal_mul (by positivity : 0 ≤ B/ε^3)]
      exact ENNReal.ofReal_le_ofReal (hg.1.trans (le_mul_of_one_le_right (by positivity) hH))
    · have hh : ε<‖x‖ := by simpa only [one_mul] using (lt_div_iff₀ hε).mp ((lt_of_not_ge hv₁).trans_le hv₀)
      rw [hg.2 (by simpa using hh),norm_zero,ENNReal.ofReal_zero]
      exact zero_le
  have heq : f=f₀+g := by
    funext y
    change coreForce ζ ε y-D y=(coreForce ζ₀ ε y-D y)+(coreForce ζ ε y-coreForce ζ₀ ε y)
    abel
  have hf₀d : DifferentiableAt ℝ f₀ x := (hfd ζ₀ hζ₀).sub (hD.differentiable (by simp) x)
  have hgd : DifferentiableAt ℝ g x := (hfd ζ hζ).sub (hfd ζ₀ hζ₀)
  rw [heq,fderiv_add hf₀d hgd]
  calc
    _ ≤ ENNReal.ofReal (‖fderiv ℝ f₀ x‖+‖fderiv ℝ g x‖) := ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = ENNReal.ofReal ‖fderiv ℝ f₀ x‖+ENNReal.ofReal ‖fderiv ℝ g x‖ :=
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ ENNReal.ofReal (A/ε^3)*signedIncrProjProfile v+ENNReal.ofReal (B/ε^3)*signedIncrProjProfile v :=
      add_le_add (hA' ε ρ hε hρ D hD hBd e x he) hg'
    _ = _ := by rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity),←add_div]

end ChaosF.S7
