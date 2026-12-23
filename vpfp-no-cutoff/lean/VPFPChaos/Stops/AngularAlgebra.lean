module

public import VPFPChaos.Stops.AngularProfile
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chain rules for the incoming test function (`VPFP-rev1.tex` L606-615, eq:generator)

For `z ≠ 0` and a function `G : ℝ × ℝ × ℝ → ℝ` (coordinates `(r, s, q)`), put
`angCoord z u = (‖z‖, -⟪z,u⟫/‖z‖, ‖z‖²‖u‖² - ⟪z,u⟫²)`. The test function is `G ∘ angCoord`.
This file computes the directional derivatives in `z` and `u`, the gradient in `u`, and the
Laplacian in `u`, in terms of the first and second derivatives of `G`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff

/-- The coordinates `(r, s, q)` of a pair: `r = ‖z‖`, `s = -⟪z,u⟫/‖z‖`,
`q = ‖z‖²‖u‖² - ⟪z,u⟫²` (`q = ℓ²`). -/
noncomputable def angCoord (z u : Pos) : ℝ × ℝ × ℝ :=
  (‖z‖, -inner ℝ z u / ‖z‖, ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)

/-- The radial profile as a function of the coordinates. -/
noncomputable def angG (a d σ r0 : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  angPsi a d σ r0 p.1 p.2.1 p.2.2

lemma angPhi_eq_angG (a d σ r0 : ℝ) (z u : Pos) :
    angPhi a d σ r0 z u = angG a d σ r0 (angCoord z u) := rfl

lemma angCoord_contDiff (z : Pos) : ContDiff ℝ 2 (angCoord z) := by
  have hz : ContDiff ℝ 2 (fun u : Pos => inner ℝ z u) := contDiff_const.inner ℝ contDiff_id
  have h2 : ContDiff ℝ 2 (fun u : Pos => ‖u‖ ^ 2) := contDiff_norm_sq ℝ
  unfold angCoord
  exact contDiff_const.prodMk ((hz.neg.div_const _).prodMk
    ((contDiff_const.mul h2).sub (hz.pow 2)))

section Line

lemma angCoord_line (z u e : Pos) (t : ℝ) :
    angCoord z (u + t • e) = (‖z‖, -inner ℝ z u / ‖z‖ + t * (-inner ℝ z e / ‖z‖),
      ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2
        + t * (2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))
        + t ^ 2 * (‖z‖ ^ 2 * ‖e‖ ^ 2 - (inner ℝ z e) ^ 2)) := by
  have h1 : ‖u + t • e‖ ^ 2 = ‖u‖ ^ 2 + t * (2 * inner ℝ u e) + t ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h2 : inner ℝ z (u + t • e) = inner ℝ z u + t * inner ℝ z e := by
    rw [inner_add_right, inner_smul_right]
  unfold angCoord
  rw [h2]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only
    ring
  · simp only
    rw [h1]
    ring

lemma angCoord_line_hasDeriv (z u e : Pos) :
    HasDerivAt (fun t : ℝ => angCoord z (u + t • e))
      (0, -inner ℝ z e / ‖z‖, 2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e)) 0 := by
  have hfun : (fun t : ℝ => angCoord z (u + t • e)) = fun t : ℝ =>
      (‖z‖, -inner ℝ z u / ‖z‖ + t * (-inner ℝ z e / ‖z‖),
        ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2
          + t * (2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))
          + t ^ 2 * (‖z‖ ^ 2 * ‖e‖ ^ 2 - (inner ℝ z e) ^ 2)) := by
    funext t; exact angCoord_line z u e t
  rw [hfun]
  have hA : HasDerivAt (fun t : ℝ => -inner ℝ z u / ‖z‖ + t * (-inner ℝ z e / ‖z‖))
      (-inner ℝ z e / ‖z‖) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (-inner ℝ z e / ‖z‖)).const_add
      (-inner ℝ z u / ‖z‖)
    simpa using this
  have hB : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2
          + t * (2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))
          + t ^ 2 * (‖z‖ ^ 2 * ‖e‖ ^ 2 - (inner ℝ z e) ^ 2))
      (2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const
      (2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))).const_add
      (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)).add
      (((hasDerivAt_pow 2 (0 : ℝ))).mul_const (‖z‖ ^ 2 * ‖e‖ ^ 2 - (inner ℝ z e) ^ 2))
    exact h1.congr_deriv (by norm_num)
  exact (hasDerivAt_const (0 : ℝ) ‖z‖).prodMk (hA.prodMk hB)

end Line

section Chain

variable {G : ℝ × ℝ × ℝ → ℝ}

lemma angCoord_fst (z u : Pos) : (angCoord z u).1 = ‖z‖ := rfl

/-- The first derivative of `G ∘ angCoord z` along a line in `u`. -/
lemma hasDerivAt_G_line (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u e : Pos) :
    HasDerivAt (fun t : ℝ => G (angCoord z (u + t • e)))
      (fderiv ℝ G (angCoord z u)
        (0, -inner ℝ z e / ‖z‖, 2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))) 0 := by
  have hpos : 0 < (angCoord z u).1 := by rw [angCoord_fst]; exact norm_pos_iff.mpr hz
  have hGd : HasFDerivAt G (fderiv ℝ G (angCoord z u)) (angCoord z u) :=
    ((hG _ hpos).differentiableAt (by norm_num)).hasFDerivAt
  have h0 : angCoord z (u + (0 : ℝ) • e) = angCoord z u := by simp
  have hGd' : HasFDerivAt G (fderiv ℝ G (angCoord z u)) (angCoord z (u + (0 : ℝ) • e)) := by
    rw [h0]; exact hGd
  exact hGd'.comp_hasDerivAt (0 : ℝ) (angCoord_line_hasDeriv z u e)

/-- The gradient of `u ↦ G(angCoord z u)` in direction `e`. -/
lemma fderiv_u_G (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u e : Pos) :
    fderiv ℝ (fun y => G (angCoord z y)) u e =
      fderiv ℝ G (angCoord z u)
        (0, -inner ℝ z e / ‖z‖, 2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e)) := by
  have hpos : 0 < (angCoord z u).1 := by rw [angCoord_fst]; exact norm_pos_iff.mpr hz
  have hGd : DifferentiableAt ℝ G (angCoord z u) := ((hG _ hpos).differentiableAt (by norm_num))
  have hfd : DifferentiableAt ℝ (fun y => G (angCoord z y)) u :=
    hGd.comp u ((angCoord_contDiff z).differentiable (by norm_num) u)
  have hline : HasDerivAt (fun t : ℝ => u + t • e) e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
    simpa using this
  have hF : HasFDerivAt (fun y => G (angCoord z y)) (fderiv ℝ (fun y => G (angCoord z y)) u)
      (u + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; exact hfd.hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hline
  have h2 := hasDerivAt_G_line hG hz u e
  exact h1.unique h2

end Chain

section ZDir

lemma angCoord_zline (z u : Pos) (t : ℝ) :
    angCoord (z + t • u) u =
      (√(‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2),
        -(inner ℝ z u + t * ‖u‖ ^ 2) / √(‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2),
        (‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2) * ‖u‖ ^ 2
          - (inner ℝ z u + t * ‖u‖ ^ 2) ^ 2) := by
  have h1 : ‖z + t • u‖ ^ 2 = ‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have h2 : inner ℝ (z + t • u) u = inner ℝ z u + t * ‖u‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h3 : ‖z + t • u‖ = √(‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2) := by
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  unfold angCoord
  rw [h2, h1, h3]

lemma angCoord_zline_hasDeriv {z : Pos} (hz : z ≠ 0) (u : Pos) :
    HasDerivAt (fun t : ℝ => angCoord (z + t • u) u)
      (inner ℝ z u / ‖z‖, -‖u‖ ^ 2 / ‖z‖ + (inner ℝ z u) ^ 2 / ‖z‖ ^ 3, 0) 0 := by
  have hfun : (fun t : ℝ => angCoord (z + t • u) u) = fun t : ℝ =>
      (√(‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2),
        -(inner ℝ z u + t * ‖u‖ ^ 2) / √(‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2),
        (‖z‖ ^ 2 + t * (2 * inner ℝ z u) + t ^ 2 * ‖u‖ ^ 2) * ‖u‖ ^ 2
          - (inner ℝ z u + t * ‖u‖ ^ 2) ^ 2) := by
    funext t; exact angCoord_zline z u t
  rw [hfun]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set A := inner ℝ z u with hA
  set B := ‖u‖ ^ 2 with hB
  have hP : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + t * (2 * A) + t ^ 2 * B) (2 * A) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 * A)).const_add (‖z‖ ^ 2)).add
      (((hasDerivAt_pow 2 (0 : ℝ))).mul_const B))
    exact h.congr_deriv (by simp)
  have hP0 : ‖z‖ ^ 2 + (0 : ℝ) * (2 * A) + (0 : ℝ) ^ 2 * B = ‖z‖ ^ 2 := by ring
  have hsqrt0 : √(‖z‖ ^ 2 + (0 : ℝ) * (2 * A) + (0 : ℝ) ^ 2 * B) = ‖z‖ := by
    rw [hP0]; exact Real.sqrt_sq hr.le
  have hPne : (‖z‖ ^ 2 + (0 : ℝ) * (2 * A) + (0 : ℝ) ^ 2 * B) ≠ 0 := by
    rw [hP0]; positivity
  have hL : HasDerivAt (fun t : ℝ => A + t * B) B 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A
    exact h.congr_deriv (by ring)
  have hsq : HasDerivAt (fun t : ℝ => √(‖z‖ ^ 2 + t * (2 * A) + t ^ 2 * B)) (A / ‖z‖) 0 := by
    have h := hP.sqrt hPne
    convert h using 1
    rw [hsqrt0]
    field_simp
  have hd : HasDerivAt (fun t : ℝ => -(A + t * B) / √(‖z‖ ^ 2 + t * (2 * A) + t ^ 2 * B))
      (-B / ‖z‖ + A ^ 2 / ‖z‖ ^ 3) 0 := by
    have h := (hL.neg).div hsq (by rw [hsqrt0]; exact hz |> fun _ => hr.ne')
    convert h using 1
    rw [hsqrt0]
    simp only [Pi.neg_apply, zero_mul, add_zero]
    field_simp
    ring
  have h3 : HasDerivAt (fun t : ℝ => (‖z‖ ^ 2 + t * (2 * A) + t ^ 2 * B) * B - (A + t * B) ^ 2)
      0 0 := by
    have h := (hP.mul_const B).sub (hL.pow 2)
    exact h.congr_deriv (by simp)
  exact hsq.prodMk (hd.prodMk h3)

end ZDir

section Derivs

variable {G : ℝ × ℝ × ℝ → ℝ}

lemma angCoord_zdiff {z : Pos} (hz : z ≠ 0) (u : Pos) :
    ContDiffAt ℝ 2 (fun z' : Pos => angCoord z' u) z := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn : ContDiffAt ℝ 2 (fun z' : Pos => ‖z'‖) z := contDiffAt_norm ℝ hz
  have hid : ContDiff ℝ 2 (fun z' : Pos => z') := contDiff_id
  have hcu : ContDiff ℝ 2 (fun _ : Pos => u) := contDiff_const
  have hi : ContDiffAt ℝ 2 (fun z' : Pos => inner ℝ z' u) z :=
    (hid.inner ℝ hcu).contDiffAt
  unfold angCoord
  exact hn.prodMk ((hi.neg.div hn hzn).prodMk
    (((hn.pow 2).mul (contDiffAt_const (𝕜 := ℝ) (c := ‖u‖ ^ 2))).sub (hi.pow 2)))

/-- The derivative of `z ↦ G(angCoord z u)` in direction `u`. -/
lemma fderiv_z_G (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u : Pos) :
    fderiv ℝ (fun z' => G (angCoord z' u)) z u =
      fderiv ℝ G (angCoord z u)
        (inner ℝ z u / ‖z‖, -‖u‖ ^ 2 / ‖z‖ + (inner ℝ z u) ^ 2 / ‖z‖ ^ 3, 0) := by
  have hpos : 0 < (angCoord z u).1 := by rw [angCoord_fst]; exact norm_pos_iff.mpr hz
  have hGd : DifferentiableAt ℝ G (angCoord z u) := ((hG _ hpos).differentiableAt (by norm_num))
  have hfd : DifferentiableAt ℝ (fun z' => G (angCoord z' u)) z :=
    hGd.comp z ((angCoord_zdiff hz u).differentiableAt (by norm_num))
  have hline : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    simpa using this
  have hF : HasFDerivAt (fun z' => G (angCoord z' u)) (fderiv ℝ (fun z' => G (angCoord z' u)) z)
      (z + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]; exact hfd.hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hline
  have h0 : angCoord (z + (0 : ℝ) • u) u = angCoord z u := by simp
  have hGd' : HasFDerivAt G (fderiv ℝ G (angCoord z u)) (angCoord (z + (0 : ℝ) • u) u) := by
    rw [h0]; exact hGd.hasFDerivAt
  have h2 := hGd'.comp_hasDerivAt (0 : ℝ) (angCoord_zline_hasDeriv hz u)
  have h1' : HasDerivAt (fun t : ℝ => G (angCoord (z + t • u) u))
      (fderiv ℝ (fun z' => G (angCoord z' u)) z u) 0 := h1
  exact h1'.unique h2

/-- The drift term: `⟪z, ∇_u G(angCoord z u)⟫ = -‖z‖ ∂_s G`. -/
lemma inner_z_grad_u_G (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u : Pos) :
    fderiv ℝ (fun u' => G (angCoord z u')) u z =
      fderiv ℝ G (angCoord z u) (0, -‖z‖, 0) := by
  rw [fderiv_u_G hG hz]
  congr 1
  have h1 : inner ℝ z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
  have h2 : inner ℝ u z = inner ℝ z u := real_inner_comm _ _
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [h1, h2]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only
    field_simp
  · simp only
    ring

/-- Second derivative in `u` along a direction, for `G ∘ angCoord z`. -/
lemma fderiv_fderiv_u_G (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u e : Pos) :
    fderiv ℝ (fderiv ℝ (fun y => G (angCoord z y))) u e e =
      fderiv ℝ (fderiv ℝ G) (angCoord z u)
          (0, -inner ℝ z e / ‖z‖, 2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))
          (0, -inner ℝ z e / ‖z‖, 2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))
        + fderiv ℝ G (angCoord z u) (0, 0, 2 * (‖z‖ ^ 2 * ‖e‖ ^ 2 - (inner ℝ z e) ^ 2)) := by
  have hpos : 0 < (angCoord z u).1 := by rw [angCoord_fst]; exact norm_pos_iff.mpr hz
  have hf2 : ContDiffAt ℝ 2 (fun y => G (angCoord z y)) u :=
    (hG _ hpos).comp u (angCoord_contDiff z).contDiffAt
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ (fun y => G (angCoord z y))) u :=
    hf2.fderiv_right (m := 1) (by norm_num)
  have hFd : HasFDerivAt (fderiv ℝ (fun y => G (angCoord z y)))
      (fderiv ℝ (fderiv ℝ (fun y => G (angCoord z y))) u) u :=
    (hfd1.differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => u + t • e) e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
    simpa using this
  have hFd' : HasFDerivAt (fderiv ℝ (fun y => G (angCoord z y)))
      (fderiv ℝ (fderiv ℝ (fun y => G (angCoord z y))) u) (u + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; exact hFd
  have h1 := hFd'.comp_hasDerivAt (0 : ℝ) hline
  have h1e := h1.clm_apply (hasDerivAt_const (0 : ℝ) e)
  -- the first derivative along the line, written with the explicit vector
  set s1 := -inner ℝ z e / ‖z‖ with hs1
  set q1 := 2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e) with hq1
  set W := ‖z‖ ^ 2 * ‖e‖ ^ 2 - (inner ℝ z e) ^ 2 with hW
  have hfun : (fun t : ℝ => fderiv ℝ (fun y => G (angCoord z y)) (u + t • e) e) =
      fun t : ℝ => fderiv ℝ G (angCoord z (u + t • e)) (0, s1, q1 + t * (2 * W)) := by
    funext t
    rw [fderiv_u_G hG hz]
    congr 1
    have h2 : inner ℝ (u + t • e) e = inner ℝ u e + t * ‖e‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h3 : inner ℝ z (u + t • e) = inner ℝ z u + t * inner ℝ z e := by
      rw [inner_add_right, real_inner_smul_right]
    rw [h2, h3, hs1, hq1, hW]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · rfl
    · ring
  have h1e2 : HasDerivAt (fun t : ℝ => fderiv ℝ (fun y => G (angCoord z y)) (u + t • e) e)
      ((fderiv ℝ (fderiv ℝ (fun y => G (angCoord z y))) u) e e) 0 := by
    have hzero : ((fderiv ℝ (fun y => G (angCoord z y)) ∘ fun t : ℝ => u + t • e) 0) 0 = 0 := by
      simp
    have h1e' := h1e
    rw [hzero, add_zero] at h1e'
    exact h1e'
  rw [hfun] at h1e2
  -- the second derivative of G along the line
  have hGd2 : ContDiffAt ℝ 1 (fderiv ℝ G) (angCoord z u) :=
    (hG _ hpos).fderiv_right (m := 1) (by norm_num)
  have hGdd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (angCoord z u)) (angCoord z u) :=
    (hGd2.differentiableAt (by norm_num)).hasFDerivAt
  have hGdd' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (angCoord z u))
      (angCoord z (u + (0 : ℝ) • e)) := by
    have h0 : angCoord z (u + (0 : ℝ) • e) = angCoord z u := by simp
    rw [h0]; exact hGdd
  have hP := angCoord_line_hasDeriv z u e
  have hDG := hGdd'.comp_hasDerivAt (0 : ℝ) hP
  have hV : HasDerivAt (fun t : ℝ => ((0 : ℝ), s1, q1 + t * (2 * W)))
      ((0 : ℝ), (0 : ℝ), 2 * W) 0 := by
    have hA0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hB0 := hasDerivAt_const (0 : ℝ) s1
    have hD : HasDerivAt (fun t : ℝ => q1 + t * (2 * W)) (2 * W) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * W)).const_add q1
      exact h.congr_deriv (by simp)
    exact hA0.prodMk (hB0.prodMk hD)
  have hRHS := hDG.clm_apply hV
  simp only [Function.comp_apply, zero_smul, add_zero, zero_mul] at hRHS
  exact h1e2.unique hRHS

end Derivs

section Sums

variable {ι : Type*} [Fintype ι]

lemma sum_inner_sq_basis (b : OrthonormalBasis ι ℝ Pos) (z : Pos) :
    ∑ i, (inner ℝ z (b i)) ^ 2 = ‖z‖ ^ 2 := by
  have h := b.sum_inner_mul_inner z z
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sq, real_inner_comm z (b i)]

lemma sum_inner_mul_inner_basis (b : OrthonormalBasis ι ℝ Pos) (z u : Pos) :
    ∑ i, inner ℝ z (b i) * inner ℝ u (b i) = inner ℝ z u := by
  have h := b.sum_inner_mul_inner z u
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_comm (b i) u]

end Sums

section Final

variable {G : ℝ × ℝ × ℝ → ℝ}

lemma lap_sum_basis (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Pos) (u : Pos) :
    Laplacian.laplacian (fun y => G (angCoord z y)) u =
      ∑ i, (fderiv ℝ (fderiv ℝ G) (angCoord z u)
            (0, -inner ℝ z (b i) / ‖z‖, 2 * (‖z‖ ^ 2 * inner ℝ u (b i) - inner ℝ z u * inner ℝ z (b i)))
            (0, -inner ℝ z (b i) / ‖z‖, 2 * (‖z‖ ^ 2 * inner ℝ u (b i) - inner ℝ z u * inner ℝ z (b i)))
          + fderiv ℝ G (angCoord z u) (0, 0, 2 * (‖z‖ ^ 2 * ‖b i‖ ^ 2 - (inner ℝ z (b i)) ^ 2))) := by
  have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y => G (angCoord z y)) b) u
  rw [h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_u_G hG hz u (b i)]

end Final

section Expand

lemma quad_expand (M : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (a c : ℝ) :
    M (0, a, c) (0, a, c) = a ^ 2 * M (0, 1, 0) (0, 1, 0)
      + a * c * (M (0, 1, 0) (0, 0, 1) + M (0, 0, 1) (0, 1, 0)) + c ^ 2 * M (0, 0, 1) (0, 0, 1) := by
  have h : ((0 : ℝ), a, c) = a • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul]
  simp
  ring

lemma lin_expand (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (w : ℝ) : L (0, 0, w) = w * L (0, 0, 1) := by
  have h : ((0 : ℝ), (0 : ℝ), w) = w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [h, map_smul, smul_eq_mul]

end Expand

section Scalar

variable {ι : Type*} [Fintype ι]

lemma S1_basis (b : OrthonormalBasis ι ℝ Pos) {z : Pos} (hz : z ≠ 0) :
    ∑ i, (-inner ℝ z (b i) / ‖z‖) ^ 2 = 1 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h : ∀ i, (-inner ℝ z (b i) / ‖z‖) ^ 2 = (inner ℝ z (b i)) ^ 2 / ‖z‖ ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_div, sum_inner_sq_basis b z]
  exact div_self (pow_ne_zero 2 hr)

lemma S2_basis (b : OrthonormalBasis ι ℝ Pos) {z : Pos} (hz : z ≠ 0) (u : Pos) :
    ∑ i, (-inner ℝ z (b i) / ‖z‖) * (2 * (‖z‖ ^ 2 * inner ℝ u (b i) - inner ℝ z u * inner ℝ z (b i)))
      = 0 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h : ∀ i, (-inner ℝ z (b i) / ‖z‖) * (2 * (‖z‖ ^ 2 * inner ℝ u (b i)
      - inner ℝ z u * inner ℝ z (b i)))
      = (-2 / ‖z‖) * (‖z‖ ^ 2 * (inner ℝ z (b i) * inner ℝ u (b i))
          - inner ℝ z u * (inner ℝ z (b i)) ^ 2) := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_inner_mul_inner_basis b z u, sum_inner_sq_basis b z]
  ring

lemma S3_basis (b : OrthonormalBasis ι ℝ Pos) (z u : Pos) :
    ∑ i, (2 * (‖z‖ ^ 2 * inner ℝ u (b i) - inner ℝ z u * inner ℝ z (b i))) ^ 2
      = 4 * ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) := by
  have h : ∀ i, (2 * (‖z‖ ^ 2 * inner ℝ u (b i) - inner ℝ z u * inner ℝ z (b i))) ^ 2
      = (4 * ‖z‖ ^ 4) * (inner ℝ u (b i)) ^ 2
        + (-8 * ‖z‖ ^ 2 * inner ℝ z u) * (inner ℝ z (b i) * inner ℝ u (b i))
        + (4 * (inner ℝ z u) ^ 2) * (inner ℝ z (b i)) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_inner_sq_basis b u,
    sum_inner_mul_inner_basis b z u, sum_inner_sq_basis b z]
  ring

lemma S4_basis (b : OrthonormalBasis ι ℝ Pos) (hcard : Fintype.card ι = 3) (z : Pos) :
    ∑ i, 2 * (‖z‖ ^ 2 * ‖b i‖ ^ 2 - (inner ℝ z (b i)) ^ 2) = 4 * ‖z‖ ^ 2 := by
  have h : ∀ i, 2 * (‖z‖ ^ 2 * ‖b i‖ ^ 2 - (inner ℝ z (b i)) ^ 2)
      = 2 * ‖z‖ ^ 2 - 2 * (inner ℝ z (b i)) ^ 2 := by
    intro i
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hn]; ring
  have hA : ∑ i, 2 * (inner ℝ z (b i)) ^ 2 = 2 * ‖z‖ ^ 2 := by
    rw [← Finset.mul_sum, sum_inner_sq_basis b z]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, hA, Finset.sum_const,
    Finset.card_univ, hcard]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end Scalar

section Assemble

lemma term_expand (M : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ)
    (a c w : ℝ) :
    M (0, a, c) (0, a, c) + L (0, 0, w) = a ^ 2 * M (0, 1, 0) (0, 1, 0)
      + a * c * (M (0, 1, 0) (0, 0, 1) + M (0, 0, 1) (0, 1, 0)) + c ^ 2 * M (0, 0, 1) (0, 0, 1)
      + w * L (0, 0, 1) := by
  rw [quad_expand, lin_expand L w]

lemma lin3 (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (x y w : ℝ) :
    L (x, y, w) = x * L (1, 0, 0) + y * L (0, 1, 0) + w * L (0, 0, 1) := by
  have h : ((x : ℝ), y, w) = x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ), (0 : ℝ))
      + w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

variable {G : ℝ × ℝ × ℝ → ℝ}

/-- The Laplacian in `u` of `G ∘ angCoord z`, in terms of the derivatives of `G`. -/
lemma lap_formula (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u : Pos) :
    Laplacian.laplacian (fun y => G (angCoord z y)) u =
      fderiv ℝ (fderiv ℝ G) (angCoord z u) (0, 1, 0) (0, 1, 0)
        + 4 * ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
          * fderiv ℝ (fderiv ℝ G) (angCoord z u) (0, 0, 1) (0, 0, 1)
        + 4 * ‖z‖ ^ 2 * fderiv ℝ G (angCoord z u) (0, 0, 1) := by
  have hcard : Fintype.card (Fin (Module.finrank ℝ Pos)) = 3 := by
    simp
  rw [lap_sum_basis hG hz (stdOrthonormalBasis ℝ Pos) u]
  simp only [term_expand]
  have e1 := S1_basis (stdOrthonormalBasis ℝ Pos) hz
  have e2 := S2_basis (stdOrthonormalBasis ℝ Pos) hz u
  have e3 := S3_basis (stdOrthonormalBasis ℝ Pos) z u
  have e4 := S4_basis (stdOrthonormalBasis ℝ Pos) hcard z
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [e1, e2, e3, e4]
  ring

/-- The operator `pairOp` applied to `G ∘ angCoord`, in terms of the derivatives of `G`. -/
lemma pairOp_formula (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) (ε a σ : ℝ)
    {z : Pos} (hz : z ≠ 0) (u : Pos) :
    pairOp ε a σ (fun z' u' => G (angCoord z' u')) z u =
      (inner ℝ z u / ‖z‖) * fderiv ℝ G (angCoord z u) (1, 0, 0)
        + (-‖u‖ ^ 2 / ‖z‖ + (inner ℝ z u) ^ 2 / ‖z‖ ^ 3) * fderiv ℝ G (angCoord z u) (0, 1, 0)
        + ε * a / ‖z‖ ^ 3 * (-‖z‖ * fderiv ℝ G (angCoord z u) (0, 1, 0))
        + 2 * σ * (fderiv ℝ (fderiv ℝ G) (angCoord z u) (0, 1, 0) (0, 1, 0)
          + 4 * ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
            * fderiv ℝ (fderiv ℝ G) (angCoord z u) (0, 0, 1) (0, 0, 1)
          + 4 * ‖z‖ ^ 2 * fderiv ℝ G (angCoord z u) (0, 0, 1)) := by
  unfold pairOp
  have h1 : inner ℝ u (gradient (fun z' => G (angCoord z' u)) z)
      = fderiv ℝ (fun z' => G (angCoord z' u)) z u := by
    rw [real_inner_comm, inner_gradient_left]
  have h2 : inner ℝ z (gradient (fun u' => G (angCoord z u')) u)
      = fderiv ℝ (fun u' => G (angCoord z u')) u z := by
    rw [real_inner_comm, inner_gradient_left]
  rw [h1, h2, fderiv_z_G hG hz u, inner_z_grad_u_G hG hz u, lap_formula hG hz u]
  rw [lin3 (fderiv ℝ G (angCoord z u)) (inner ℝ z u / ‖z‖)
    (-‖u‖ ^ 2 / ‖z‖ + (inner ℝ z u) ^ 2 / ‖z‖ ^ 3) 0]
  rw [lin3 (fderiv ℝ G (angCoord z u)) 0 (-‖z‖) 0]
  ring

end Assemble

section GradNorm

variable {G : ℝ × ℝ × ℝ → ℝ}

/-- The gradient in `u` of `G ∘ angCoord z`: `∇_u = -(G_s/r) z + 2G_q (r²u - ⟪z,u⟫z)`. -/
lemma grad_u_G (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u : Pos) :
    gradient (fun y => G (angCoord z y)) u =
      (-(fderiv ℝ G (angCoord z u) (0, 1, 0)) / ‖z‖) • z
        + (2 * fderiv ℝ G (angCoord z u) (0, 0, 1)) •
            (‖z‖ ^ 2 • u - inner ℝ z u • z) := by
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left, fderiv_u_G hG hz u e]
  rw [lin3 (fderiv ℝ G (angCoord z u)) 0 (-inner ℝ z e / ‖z‖)
      (2 * (‖z‖ ^ 2 * inner ℝ u e - inner ℝ z u * inner ℝ z e))]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
  ring

lemma normSq_grad_u_G (hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 G p) {z : Pos}
    (hz : z ≠ 0) (u : Pos) :
    ‖gradient (fun y => G (angCoord z y)) u‖ ^ 2
      = (fderiv ℝ G (angCoord z u) (0, 1, 0)) ^ 2
        + 4 * ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
          * (fderiv ℝ G (angCoord z u) (0, 0, 1)) ^ 2 := by
  rw [grad_u_G hG hz u, ← real_inner_self_eq_norm_sq]
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u z, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  field_simp
  ring

end GradNorm

end VPFPChaos
