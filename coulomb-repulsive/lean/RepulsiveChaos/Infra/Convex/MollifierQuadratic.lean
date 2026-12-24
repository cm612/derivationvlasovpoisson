module

public import RepulsiveChaos.Infra.Convex.Mollifier
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Group.Integral

/-! Mollification preserves the Hessian of an affine quadratic polynomial. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology Convolution InnerProductSpace

noncomputable def quadraticModel {d : ℕ} (a : ℝ) (b : Space d) (L : Space d →L[ℝ] Space d)
    (z : Space d) : ℝ := a + inner ℝ b z + (1/2:ℝ) * inner ℝ (L z) z

theorem quadraticModel_continuous {d : ℕ} (a : ℝ) (b : Space d) (L : Space d →L[ℝ] Space d) :
    Continuous (quadraticModel a b L) := by
  unfold quadraticModel
  fun_prop

theorem gradient_quadraticModel {d : ℕ} (a : ℝ) (b : Space d) (L : Space d →L[ℝ] Space d)
    (hL : SelfAdjointNonneg L) :
    gradient (quadraticModel a b L) = fun z => b + L z := by
  funext z
  have hq := (((hasFDerivAt_const a z).add (innerSL ℝ b).hasFDerivAt).add
    ((HasFDerivAt.inner ℝ L.hasFDerivAt (hasFDerivAt_id z)).const_smul (1/2:ℝ)))
  have hq' : HasFDerivAt (quadraticModel a b L) (innerSL ℝ (b+L z)) z := by
    convert hq using 1
    · rfl
    · ext w
      simp only [add_apply, zero_apply, innerSL_apply_apply, smul_apply, smul_eq_mul,
        comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, id_apply, id_eq, inner_add_left]
      rw [hL.1, real_inner_comm w]
      rw [show inner ℝ (L w) z = inner ℝ z (L w) from real_inner_comm z (L w)]
      ring
  have hg := hq'.hasGradientAt.gradient
  change gradient (quadraticModel a b L) z = (toDual ℝ (Space d)).symm ((toDual ℝ (Space d)) (b+L z)) at hg
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hg

private theorem odd_integral_zero {d : ℕ} {f : Space d → ℝ} (hf : ∀ z, f (-z) = -f z) :
    (∫ z, f z) = 0 := by
  have h : (∫ z, f (-z)) = ∫ z, f z := integral_neg_eq_self f volume
  simp_rw [hf, integral_neg] at h
  linarith

theorem convolution_quadraticModel {d : ℕ} (a : ℝ) (b : Space d) (L : Space d →L[ℝ] Space d)
    (hL : SelfAdjointNonneg L) :
    quadraticModel a b L ⋆[lsmul ℝ ℝ, volume] smoothingKernel d =
      fun x => quadraticModel a b L x +
        ∫ z, ((1/2:ℝ)*inner ℝ (L z) z) * smoothingKernel d z := by
  funext x
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  let q := quadraticModel a b L
  let η := smoothingKernel d
  let p (z : Space d) : ℝ := (1/2:ℝ)*inner ℝ (L z) z
  let l (z : Space d) : ℝ := inner ℝ (b+L x) z
  have hpoly (z : Space d) : q (x-z) = q x - l z + p z := by
    simp only [q, p, l, quadraticModel, map_sub, inner_sub_left, inner_sub_right, inner_add_left]
    rw [hL.1 z x, real_inner_comm z (L x)]
    ring
  have hi (g : Space d → ℝ) (hg : Continuous g) : Integrable (fun z => g z * η z) volume :=
    (hg.mul (smoothingKernel_smooth d (n := 0)).continuous).integrable_of_hasCompactSupport
      (smoothingKernel_compact d).mul_left
  have hp : Continuous p := by unfold p; fun_prop
  have hl : Continuous l := (innerSL ℝ (b+L x)).continuous
  change (∫ z, q (x-z) * η z) = q x + ∫ z, p z * η z
  simp_rw [hpoly, add_mul, sub_mul]
  have hI := hi (fun _ => q x) continuous_const
  have ha := integral_add (hI.sub (hi l hl)) (hi p hp)
  dsimp only [Pi.sub_apply] at ha
  rw [ha, integral_sub hI (hi l hl), integral_const_mul]
  change q x * (∫ z, smoothingKernel d z) - (∫ z, l z * η z) + (∫ z, p z * η z) = _
  rw [smoothingKernel_integral]
  rw [odd_integral_zero (f := fun z => l z * η z) (fun z => by
    simp [l, η, smoothingKernel, (unitBump d).normed_neg])]
  ring

theorem hessian_convolution_quadraticModel {d : ℕ} (a : ℝ) (b : Space d) (L : Space d →L[ℝ] Space d)
    (hL : SelfAdjointNonneg L) (x : Space d) :
    fderiv ℝ (gradient (quadraticModel a b L ⋆[lsmul ℝ ℝ, volume] smoothingKernel d)) x = L := by
  rw [convolution_quadraticModel a b L hL]
  have he : gradient (fun x => quadraticModel a b L x +
        ∫ z, ((1/2:ℝ)*inner ℝ (L z) z) * smoothingKernel d z) =
        gradient (quadraticModel a b L) := by
    funext y
    unfold gradient
    rw [fderiv_add_const]
  rw [he, gradient_quadraticModel a b L hL]
  exact ((hasFDerivAt_const b x).add L.hasFDerivAt).fderiv.trans (zero_add L)

end RepulsiveChaos.ConvexProof
