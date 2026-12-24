module
public import ChaosF.Section4.Proofs.ContactJump
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def contactHess (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

theorem contact_hess_direction (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x e d : E) :
    contactHess f x e d = fderiv ℝ (fun y => fderiv ℝ f y d) x e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const d)]
  simp [contactHess,ContinuousLinearMap.flip_apply]

theorem contact_hess_mul (f g : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x e d : E) :
    contactHess (fun y => f y*g y) x e d =
      f x*contactHess g x e d + g x*contactHess f x e d +
        fderiv ℝ f x e * fderiv ℝ g x d + fderiv ℝ g x e * fderiv ℝ f x d := by
  have hf' := hf.differentiable (by simp)
  have hg' := hg.differentiable (by simp)
  have hfD : Differentiable ℝ (fun y => fderiv ℝ f y d) :=
    ((hf.fderiv_right (m:=1) (by simp)).differentiable (by norm_num)).clm_apply (differentiable_const d)
  have hgD : Differentiable ℝ (fun y => fderiv ℝ g y d) :=
    ((hg.fderiv_right (m:=1) (by simp)).differentiable (by norm_num)).clm_apply (differentiable_const d)
  rw [contact_hess_direction _ (hf.mul hg),contact_hess_direction _ hf,contact_hess_direction _ hg]
  have he : (fun y => fderiv ℝ (fun y => f y*g y) y d) =
      fun y => f y*(fderiv ℝ g y d)+g y*(fderiv ℝ f y d) := by
    funext y
    rw [fderiv_fun_mul (hf' y) (hg' y)]
    simp [smul_eq_mul]
  rw [he]
  have h1 : DifferentiableAt ℝ (fun y => f y*(fderiv ℝ g y) d) x :=
    hf'.differentiableAt.mul hgD.differentiableAt
  have h2 : DifferentiableAt ℝ (fun y => g y*(fderiv ℝ f y) d) x :=
    hg'.differentiableAt.mul hfD.differentiableAt
  rw [fderiv_fun_add h1 h2,
    fderiv_fun_mul (hf' x) (hgD x),
    fderiv_fun_mul (hg' x) (hfD x)]
  simp [smul_eq_mul]
  ring

theorem contact_hess_affine (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (L : E →L[ℝ] E) (a x e d : E) :
    contactHess (fun y => f (a+L y)) x e d =
      contactHess f (a+L x) (L e) (L d) := by
  let f' := fun y => f (a+y)
  have h' : ContDiff ℝ (⊤ : ℕ∞) f' := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun y => f (a+L y)) = f' ∘ L := rfl
  let m : Fin 2 → E := ![e,d]
  have h1 := congrArg (fun M : E [×2]→L[ℝ] ℝ => M m)
    (L.iteratedFDeriv_comp_right h' x (i:=2) (by simp))
  have hshift : iteratedFDeriv ℝ 2 f' (L x) = iteratedFDeriv ℝ 2 f (a+L x) :=
    iteratedFDeriv_comp_add_left 2 a (L x)
  rw [hshift] at h1
  simpa [←he,iteratedFDeriv_two_apply,contactHess,m,ContinuousMultilinearMap.compContinuousLinearMap_apply] using h1

theorem contact_fderiv_affine (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (L : E →L[ℝ] E) (a x d : E) :
    fderiv ℝ (fun y => f (a+L y)) x d = fderiv ℝ f (a+L x) (L d) := by
  have h := ((hf.differentiable (by simp)).differentiableAt (x := a+L x)).hasFDerivAt.comp x
    (L.hasFDerivAt.const_add a)
  exact congrArg (fun M : E →L[ℝ] ℝ => M d) h.fderiv

end ChaosF.Proofs
