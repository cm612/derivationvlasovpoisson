module

public import RieszChaos.ProofsB.S5.S5InverseToolkit
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Generic mean-value and norm-coercivity lemmas for two-preimage estimates

These are the finite-dimensional real normed-space lemmas used to turn a
first-derivative perturbation bound on a convex set into quantitative
injectivity and coarse preimage separation.  The linear forms use
`S5InverseToolkit.norm_sub_le_inv_mul` and the scaled `u • id` perturbation
identities of the inverse toolkit; the nonlinear forms use the convex mean
value inequality for `fderiv`.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos.ProofsB.S5InverseToolkit

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear norm-coercivity near the identity: a linear map within `1/20` of
`id` cannot contract a difference by more than `20/19`. -/
lemma clm_norm_sub_le_of_close_id
    (T : E →L[ℝ] E) (hT : ‖T - (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ))
    (x y : E) :
    ‖x - y‖ ≤ (20 / 19 : ℝ) * ‖T x - T y‖ := by
  have h0 := norm_nonneg (T - ContinuousLinearMap.id ℝ E)
  have hlt : ‖T - (1 : E →L[ℝ] E)‖ < 1 := by nlinarith [hT, h0]
  have h := norm_sub_le_inv_mul T hlt x y
  have hden : 0 < 1 - ‖T - (1 : E →L[ℝ] E)‖ := by linarith
  have hinv : (1 - ‖T - (1 : E →L[ℝ] E)‖)⁻¹ ≤ (20 / 19 : ℝ) := by
    rw [inv_le_comm₀ hden (by norm_num)]
    linarith
  calc ‖x - y‖ ≤ (1 - ‖T - (1 : E →L[ℝ] E)‖)⁻¹ * ‖T x - T y‖ := h
    _ ≤ (20 / 19 : ℝ) * ‖T x - T y‖ :=
      mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-- Scaled linear norm-coercivity near `u • id`, using the scaled inverse
identities of `S5InverseToolkit`. -/
lemma clm_norm_sub_le_of_close_scaled
    (u : ℝ) (hu : 0 < u) (T : E →L[ℝ] E)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u)
    (x y : E) :
    ‖x - y‖ ≤ (20 / 19 : ℝ) * u⁻¹ * ‖T x - T y‖ := by
  let B : E →L[ℝ] E := (u⁻¹ : ℝ) • T
  have hB_le : ‖B - (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) := by
    have hnorm : ‖B - (1 : E →L[ℝ] E)‖ =
        u⁻¹ * ‖T - u • (1 : E →L[ℝ] E)‖ := by
      simpa [B] using norm_scaledA_eq u hu T
    rw [hnorm]
    calc u⁻¹ * ‖T - u • (1 : E →L[ℝ] E)‖
        ≤ u⁻¹ * ((1 / 20 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hu.le)
      _ = (1 / 20 : ℝ) := by field_simp [hu.ne']
  have hB_lt : ‖B - (1 : E →L[ℝ] E)‖ < 1 := by
    have h0 := norm_nonneg (B - ContinuousLinearMap.id ℝ E)
    nlinarith [hB_le, h0]
  have hmain := norm_sub_le_inv_mul B hB_lt x y
  have hden : 0 < 1 - ‖B - (1 : E →L[ℝ] E)‖ := by linarith
  have hinv : (1 - ‖B - (1 : E →L[ℝ] E)‖)⁻¹ ≤ (20 / 19 : ℝ) := by
    rw [inv_le_comm₀ hden (by norm_num)]
    linarith
  have hBxy : B x - B y = (u⁻¹ : ℝ) • (T x - T y) := by
    change (u⁻¹ : ℝ) • T x - (u⁻¹ : ℝ) • T y = (u⁻¹ : ℝ) • (T x - T y)
    rw [smul_sub]
  have hnormB : ‖B x - B y‖ = u⁻¹ * ‖T x - T y‖ := by
    rw [hBxy, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu)]
  have hnonneg : 0 ≤ u⁻¹ * ‖T x - T y‖ :=
    mul_nonneg (inv_nonneg.mpr hu.le) (norm_nonneg _)
  calc ‖x - y‖ ≤ (1 - ‖B - (1 : E →L[ℝ] E)‖)⁻¹ * ‖B x - B y‖ := hmain
    _ = (1 - ‖B - (1 : E →L[ℝ] E)‖)⁻¹ *
          (u⁻¹ * ‖T x - T y‖) := by rw [hnormB]
    _ ≤ (20 / 19 : ℝ) * (u⁻¹ * ‖T x - T y‖) :=
      mul_le_mul_of_nonneg_right hinv hnonneg
    _ = (20 / 19 : ℝ) * u⁻¹ * ‖T x - T y‖ := by ring

/-- Linear injectivity near `id`. -/
lemma eq_of_clm_close_id
    (T : E →L[ℝ] E) (hT : ‖T - (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ))
    {x y : E} (hxy : T x = T y) : x = y := by
  have h := clm_norm_sub_le_of_close_id T hT x y
  have hzero : ‖x - y‖ ≤ 0 := by simpa [hxy] using h
  have hnorm : ‖x - y‖ = 0 := le_antisymm hzero (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Scaled linear injectivity near `u • id`, `u > 0`. -/
lemma eq_of_clm_close_scaled
    (u : ℝ) (hu : 0 < u) (T : E →L[ℝ] E)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u)
    {x y : E} (hxy : T x = T y) : x = y := by
  have h := clm_norm_sub_le_of_close_scaled u hu T hT x y
  have hzero : ‖x - y‖ ≤ 0 := by simpa [hxy] using h
  have hnorm : ‖x - y‖ = 0 := le_antisymm hzero (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end Linear

section Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mean-value / norm-coercivity estimate on a convex set: if
`‖fderiv f w - id‖ ≤ δ` with `δ < 1` on a convex set `S`, then two points of
`S` can be separated by the values of `f` at least by `1 - δ`. -/
theorem norm_sub_le_of_convex_fderiv_close_id
    {S : Set E} (hS : Convex ℝ S) {f : E → E}
    (hf : ∀ w ∈ S, DifferentiableAt ℝ f w)
    {δ : ℝ} (_hδ : 0 ≤ δ) (_hδ1 : δ < 1)
    (hderiv : ∀ w ∈ S,
      ‖fderiv ℝ f w - (1 : E →L[ℝ] E)‖ ≤ δ)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    (1 - δ) * ‖x - y‖ ≤ ‖f x - f y‖ := by
  have hMVT := hS.norm_image_sub_le_of_norm_fderiv_le'
    (f := f) (φ := (1 : E →L[ℝ] E)) (C := δ)
    (fun w hw => hf w hw) hderiv hx hy
  have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hMVT' : ‖f y - f x - (y - x)‖ ≤ δ * ‖x - y‖ := by
    simpa [hnorm] using hMVT
  have hbound : ‖f x - f y - (x - y)‖ ≤ δ * ‖x - y‖ := by
    have hneg : f x - f y - (x - y) = -(f y - f x - (y - x)) := by abel
    rw [hneg, norm_neg]
    exact hMVT'
  have htri : ‖x - y‖ ≤ ‖f x - f y‖ + ‖f x - f y - (x - y)‖ := by
    have hEq : x - y = (f x - f y) - (f x - f y - (x - y)) := by abel
    calc ‖x - y‖ = ‖(f x - f y) - (f x - f y - (x - y))‖ := congrArg norm hEq
      _ ≤ ‖f x - f y‖ + ‖f x - f y - (x - y)‖ := norm_sub_le _ _
  nlinarith [htri, hbound]

/-- Scaled mean-value / norm-coercivity estimate on a convex set: if
`‖fderiv f w - u • id‖ ≤ (1/20) u` on a convex set `S`, then
`(19/20) u ‖x - y‖ ≤ ‖f x - f y‖`. -/
theorem norm_sub_le_of_convex_fderiv_close_scaled
    {S : Set E} (hS : Convex ℝ S) {f : E → E}
    (hf : ∀ w ∈ S, DifferentiableAt ℝ f w)
    (u : ℝ) (hu : 0 < u)
    (hderiv : ∀ w ∈ S,
      ‖fderiv ℝ f w - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    (19 / 20 : ℝ) * u * ‖x - y‖ ≤ ‖f x - f y‖ := by
  have hMVT := hS.norm_image_sub_le_of_norm_fderiv_le'
    (f := f) (φ := u • (1 : E →L[ℝ] E)) (C := (1 / 20 : ℝ) * u)
    (fun w hw => hf w hw) hderiv hx hy
  have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hMVT' : ‖f y - f x - u • (y - x)‖ ≤ (1 / 20 : ℝ) * u * ‖x - y‖ := by
    have hfun : (u • (1 : E →L[ℝ] E)) (y - x) = u • (y - x) := by
      simp
    rw [hfun] at hMVT
    simpa [hnorm] using hMVT
  have hbound : ‖f x - f y - u • (x - y)‖ ≤ (1 / 20 : ℝ) * u * ‖x - y‖ := by
    have hneg : f x - f y - u • (x - y) = -(f y - f x - u • (y - x)) := by
      rw [smul_sub, smul_sub]
      abel
    rw [hneg, norm_neg]
    exact hMVT'
  have htri : u * ‖x - y‖ ≤ ‖f x - f y‖ + ‖f x - f y - u • (x - y)‖ := by
    have hEq : u • (x - y) = (f x - f y) - (f x - f y - u • (x - y)) := by abel
    calc u * ‖x - y‖ = ‖u • (x - y)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
      _ = ‖(f x - f y) - (f x - f y - u • (x - y))‖ := congrArg norm hEq
      _ ≤ ‖f x - f y‖ + ‖f x - f y - u • (x - y)‖ :=
          norm_sub_le (f x - f y) (f x - f y - u • (x - y))
  have hpos : 0 ≤ ‖x - y‖ := norm_nonneg _
  nlinarith [htri, hbound, hu, hpos]

/-- Section injectivity on a convex set from the identity-perturbation
bound. -/
theorem eq_of_convex_fderiv_close_id
    {S : Set E} (hS : Convex ℝ S) {f : E → E}
    (hf : ∀ w ∈ S, DifferentiableAt ℝ f w)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hderiv : ∀ w ∈ S,
      ‖fderiv ℝ f w - (1 : E →L[ℝ] E)‖ ≤ δ)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : f x = f y) : x = y := by
  have h := norm_sub_le_of_convex_fderiv_close_id hS hf hδ hδ1 hderiv hx hy
  have hzero : (1 - δ) * ‖x - y‖ ≤ 0 := by simpa [hxy] using h
  have hpos : 0 < 1 - δ := by linarith
  have hnorm0 : ‖x - y‖ = 0 := by
    by_contra hne
    have hposnorm : 0 < ‖x - y‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hpos hposnorm]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Section injectivity on a convex set from the scaled-perturbation bound. -/
theorem eq_of_convex_fderiv_close_scaled
    {S : Set E} (hS : Convex ℝ S) {f : E → E}
    (hf : ∀ w ∈ S, DifferentiableAt ℝ f w)
    (u : ℝ) (hu : 0 < u)
    (hderiv : ∀ w ∈ S,
      ‖fderiv ℝ f w - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : f x = f y) : x = y := by
  have h := norm_sub_le_of_convex_fderiv_close_scaled hS hf u hu hderiv hx hy
  have hzero : (19 / 20 : ℝ) * u * ‖x - y‖ ≤ 0 := by simpa [hxy] using h
  have hcoef : 0 < (19 / 20 : ℝ) * u := by positivity
  have hnorm0 : ‖x - y‖ = 0 := by
    by_contra hne
    have hposnorm : 0 < ‖x - y‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hcoef hposnorm]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end Nonlinear

end RieszChaos.ProofsB.S5TwoPreimage
