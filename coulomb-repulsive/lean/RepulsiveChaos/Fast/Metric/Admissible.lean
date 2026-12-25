module
public import RepulsiveChaos.Fast.Metric.VarianceBounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal NNReal Classical Topology

theorem metric_hessian_inner {d : ℕ} {f : Space d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (z x y : Space d) :
    inner ℝ (fderiv ℝ (gradient f) z x) y = fderiv ℝ (fderiv ℝ f) z x y := by
  have hG := gradient_differentiable_of_contDiff hf z
  have hF := ((hf.fderiv_right (m:=1) (by simp)).differentiable (by simp)) z
  have h₁ := (innerSL ℝ y).hasFDerivAt.comp z hG.hasFDerivAt
  have h₂ := (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp z hF.hasFDerivAt
  have he : (fun z => innerSL ℝ y (gradient f z)) = fun z => (ContinuousLinearMap.apply ℝ ℝ y) (fderiv ℝ f z) := by
    funext z
    exact inner_gradient_eq f z y
  have he' : ((innerSL ℝ y) ∘ gradient f) = (ContinuousLinearMap.apply ℝ ℝ y) ∘ fderiv ℝ f := he
  rw [he'] at h₁
  have h := congrArg (fun L : Space d →L[ℝ] ℝ => L x) (h₁.unique h₂)
  change inner ℝ y (fderiv ℝ (gradient f) z x) = fderiv ℝ (fderiv ℝ f) z x y at h
  rw [real_inner_comm]
  exact h

theorem metric_hessian_symmetric {d : ℕ} {f : Space d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (z x y : Space d) :
    inner ℝ (fderiv ℝ (gradient f) z x) y = inner ℝ (fderiv ℝ (gradient f) z y) x := by
  rw [metric_hessian_inner hf,metric_hessian_inner hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) x y

theorem metric_psd_opNorm {d : ℕ} (L : Space d →L[ℝ] Space d) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ x y, inner ℝ (L x) y = inner ℝ (L y) x)
    (hQ : ∀ x, 0 ≤ inner ℝ (L x) x ∧ inner ℝ (L x) x ≤ B*‖x‖^2) :
    ‖L‖ ≤ B := by
  apply L.opNorm_le_bound' hB
  intro x hx
  have hx0 : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) hx.symm
  by_cases hL : ‖L x‖ = 0
  · rw [hL]; positivity
  have hL0 : 0 < ‖L x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL)
  let y := (‖x‖/‖L x‖) • L x
  have hy : ‖y‖ = ‖x‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hx0.le hL0.le)]
    field_simp
  have hxy : inner ℝ (L x) y = ‖x‖*‖L x‖ := by
    unfold y
    rw [inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
    <;> ring
  have hpol : 4*inner ℝ (L x) y =
      inner ℝ (L (x+y)) (x+y)-inner ℝ (L (x-y)) (x-y) := by
    simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
    rw [hs y x]
    ring
  have hnorm : ‖x+y‖ ≤ 2*‖x‖ := by
    linarith [norm_add_le x y,hy]
  have h := (hQ (x+y)).2
  have h' := (hQ (x-y)).1
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hB
  rw [hxy] at hpol
  have hmain : 4*‖x‖*‖L x‖ ≤ 4*‖x‖*(B*‖x‖) := by nlinarith only [hpol,h,h',hh]
  exact le_of_mul_le_mul_left hmain (by positivity)

theorem softmax_convexLip_hessian {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    ConvexLip (softmaxTest φ center R u) ∧
      ∀ z, ‖fderiv ℝ (gradient (softmaxTest φ center R u)) z‖ ≤ u⁻¹ := by
  let f := softmaxTest φ center R u
  have hC := softmax_contDiff hd hφ center hR hu
  have hQ (z h : Space d) : 0 ≤ quad f z h ∧ quad f z h ≤ u⁻¹*‖h‖^2 := by
    have hh := (softmax_derivs hd hφ center hR hu z h).2
    rw [show quad f z h = quad (softmaxTest φ center R u) z h from rfl,hh]
    have hv := softmax_var_bounds hd hφ center hR hu z h
    exact ⟨mul_nonneg (inv_nonneg.mpr hu.le) hv.1,mul_le_mul_of_nonneg_left hv.2 (inv_nonneg.mpr hu.le)⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    let h := y-x
    let g (t : ℝ) := f (x+t • h)
    have hline (t : ℝ) : HasDerivAt (fun t : ℝ => x+t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hg (t : ℝ) : HasDerivAt g (inner ℝ h (gradient f (x+t • h))) t := by
      have hf := (hC.differentiable (by simp) (x+t • h)).hasFDerivAt
      have hh := hf.comp_hasDerivAt t (hline t)
      rwa [inner_gradient_eq]
    have hg' : deriv g = fun t => inner ℝ h (gradient f (x+t • h)) := by
      funext t; exact (hg t).deriv
    have hgg (t : ℝ) : HasDerivAt (deriv g) (quad f (x+t • h) h) t := by
      rw [hg']
      have hG := (gradient_differentiable_of_contDiff hC (x+t • h)).hasFDerivAt
      have hh := hG.comp_hasDerivAt t (hline t)
      have hI := (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt t hh
      simpa [quad,Function.comp_def,innerSL_apply_apply,real_inner_comm] using hI
    have hc := convexOn_univ_of_deriv2_nonneg (fun t => (hg t).differentiableAt)
      (fun t => (hgg t).differentiableAt) (fun t => by rw [Function.iterate_succ_apply',Function.iterate_one,(hgg t).deriv]; exact (hQ _ _).1)
    have hh := hc.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,g,zero_smul,add_zero,one_smul] at hh
    have he : x+b • h = a • x+b • y := by
      unfold h
      rw [smul_sub]
      have ha' : a=1-b := by linarith
      rw [ha',sub_smul,one_smul]
      abel
    rw [he,show x+h=y by unfold h; abel] at hh
    exact hh
  · apply lipschitzWith_of_nnNorm_fderiv_le (hC.differentiable (by simp))
    intro z
    change ‖fderiv ℝ f z‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro h
    rw [← inner_gradient_eq,real_inner_comm,Real.norm_eq_abs,(softmax_derivs hd hφ center hR hu z h).1,one_mul]
    exact softmax_mean_bound hd hφ center hR hu z h
  · intro z
    exact metric_psd_opNorm _ _ (inv_nonneg.mpr hu.le) (metric_hessian_symmetric hC z) (hQ z)

end RepulsiveChaos
