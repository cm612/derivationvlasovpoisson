module

public import VPFPChaos.Hierarchy.WeightReg
public import VPFPChaos.Tracking.A4.A4WeightAdj
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A4 support: calculus of the Gaussian-polynomial weight `w`

This file verifies that the explicit coefficient `trkA4_LstarW` is the actual adjoint
weight expression for the backward generator:
`LstarW = -v·∇_x w - E_s(x)·∇_v w + ν Δ_v w`.
The two gradients and the velocity Laplacian are computed from
`(1+|x|²)^{-m/2} e^{-λ|v|²}` using the Fréchet derivative of the norm square and of
`Real.exp`, plus the `Gaussian` Laplacian formula from Part C.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Fréchet derivative of `(1+|x|²)^p`. -/
lemma trkA4_hasFDerivAt_one_add_norm_sq_rpow (p : ℝ) (x : Pos) :
    HasFDerivAt (fun y : Pos => (1 + ‖y‖ ^ 2) ^ p)
      ((p * (1 + ‖x‖ ^ 2) ^ (p - 1)) • ((2 : ℝ) • innerSL ℝ x)) x := by
  have hq : HasFDerivAt (fun y : Pos => 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have hsq0 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have heq : ((2 : ℕ) • innerSL ℝ x : Pos →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ x := by
      ext y
      simp [nsmul_eq_mul]
    rw [heq] at hsq0
    simpa using hsq0.const_add (1 : ℝ)
  have hqx : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  exact hq.rpow_const (Or.inl hqx)

/-- Gradient of `(1+|x|²)^p`. -/
lemma trkA4_gradient_one_add_norm_sq_rpow (p : ℝ) (x : Pos) :
    gradient (fun y : Pos => (1 + ‖y‖ ^ 2) ^ p) x =
      (2 * p * (1 + ‖x‖ ^ 2) ^ (p - 1)) • x := by
  have hfd := trkA4_hasFDerivAt_one_add_norm_sq_rpow p x
  have hinner : ∀ y : Pos,
      inner ℝ (gradient (fun z : Pos => (1 + ‖z‖ ^ 2) ^ p) x) y =
        inner ℝ ((2 * p * (1 + ‖x‖ ^ 2) ^ (p - 1)) • x) y := by
    intro y
    rw [inner_gradient_left, hfd.fderiv]
    simp [innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  exact ext_inner_right ℝ hinner

/-- Fréchet derivative of `exp(-λ|v|²)`. -/
lemma trkA4_hasFDerivAt_exp_neg_mul_norm_sq (lam : ℝ) (v : Pos) :
    HasFDerivAt (fun w : Pos => Real.exp (-(lam * ‖w‖ ^ 2)))
      (Real.exp (-(lam * ‖v‖ ^ 2)) • ((-lam) • ((2 : ℝ) • innerSL ℝ v))) v := by
  have h := (VPFPChaos.Hierarchy.gauss_hasFDerivAt (-lam) v)
  have hfun : (fun w : Pos => Real.exp ((-lam) * ‖w‖ ^ 2)) =
      fun w : Pos => Real.exp (-(lam * ‖w‖ ^ 2)) := by
    funext w
    congr 1
    ring
  rw [hfun] at h
  have heq : ((2 : ℕ) • innerSL ℝ v : Pos →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ v := by
    ext y
    simp [nsmul_eq_mul]
  simpa [show (-lam) * ‖v‖ ^ 2 = -(lam * ‖v‖ ^ 2) by ring, heq] using h

/-- Gradient of `exp(-λ|v|²)`. -/
lemma trkA4_gradient_exp_neg_mul_norm_sq (lam : ℝ) (v : Pos) :
    gradient (fun w : Pos => Real.exp (-(lam * ‖w‖ ^ 2))) v =
      ((-2 * lam * Real.exp (-(lam * ‖v‖ ^ 2))) • v) := by
  have hfd := trkA4_hasFDerivAt_exp_neg_mul_norm_sq lam v
  have hinner : ∀ y : Pos,
      inner ℝ (gradient (fun w : Pos => Real.exp (-(lam * ‖w‖ ^ 2))) v) y =
        inner ℝ ((-2 * lam * Real.exp (-(lam * ‖v‖ ^ 2))) • v) y := by
    intro y
    rw [inner_gradient_left, hfd.fderiv]
    simp [innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  exact ext_inner_right ℝ hinner

/-- The slice `x ↦ w(x,v)` has derivative `g(v) • ∇_x f(x)`. -/
lemma trkA4_fderiv_w_fst (m lam : ℝ) (x v : Pos) (y : Pos) :
    fderiv ℝ (fun x' : Pos => trkA4_w m lam (x', v)) x y =
      Real.exp (-(lam * ‖v‖ ^ 2)) *
        fderiv ℝ (fun x' : Pos => (1 + ‖x'‖ ^ 2) ^ (-(m / 2))) x y := by
  have hf := trkA4_hasFDerivAt_one_add_norm_sq_rpow (-(m / 2)) x
  have hslice : (fun x' : Pos => trkA4_w m lam (x', v)) =
      fun x' : Pos => Real.exp (-(lam * ‖v‖ ^ 2)) *
        ((1 + ‖x'‖ ^ 2) ^ (-(m / 2))) := by
    funext x'
    simp only [trkA4_w]
    ring
  rw [hslice]
  have h := hf.const_mul (Real.exp (-(lam * ‖v‖ ^ 2)))
  rw [h.fderiv, hf.fderiv]
  simp [smul_eq_mul]

/-- The slice `v ↦ w(x,v)` has derivative `f(x) • ∇_v g(v)`. -/
lemma trkA4_fderiv_w_snd (m lam : ℝ) (x v : Pos) (y : Pos) :
    fderiv ℝ (fun v' : Pos => trkA4_w m lam (x, v')) v y =
      (1 + ‖x‖ ^ 2) ^ (-(m / 2)) *
        fderiv ℝ (fun v' : Pos => Real.exp (-(lam * ‖v'‖ ^ 2))) v y := by
  have hg := trkA4_hasFDerivAt_exp_neg_mul_norm_sq lam v
  have hslice : (fun v' : Pos => trkA4_w m lam (x, v')) =
      fun v' : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2)) *
        Real.exp (-(lam * ‖v'‖ ^ 2)) := by
    funext v'
    simp only [trkA4_w]
  rw [hslice]
  have h := hg.const_mul ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
  rw [h.fderiv, hg.fderiv]
  simp [smul_eq_mul]

/-- Velocity Laplacian of the weight slice. -/
lemma trkA4_laplacian_w_snd (m lam : ℝ) (x v : Pos) :
    Laplacian.laplacian (fun v' : Pos => trkA4_w m lam (x, v')) v =
      (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam) * trkA4_w m lam (x, v) := by
  have hslice : (fun v' : Pos => trkA4_w m lam (x, v')) =
      ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) • (fun v' : Pos => Real.exp (-(lam * ‖v'‖ ^ 2))) := by
    funext v'
    simp only [Pi.smul_apply, smul_eq_mul, trkA4_w]
  rw [hslice]
  have hcont : ContDiffAt ℝ 2 (fun v' : Pos => Real.exp (-(lam * ‖v'‖ ^ 2))) v := by
    have hsq : ContDiffAt ℝ 2 (fun v' : Pos => -(lam * ‖v'‖ ^ 2)) v := by
      have hn2 : ContDiff ℝ 2 (fun v' : Pos => ‖v'‖ ^ 2) := contDiff_norm_sq ℝ
      exact (contDiff_const.mul hn2).neg.contDiffAt
    exact (Real.contDiff_exp.contDiffAt).comp v hsq
  rw [InnerProductSpace.laplacian_smul _ hcont]
  simp only [smul_eq_mul]
  have hslap : (fun v' : Pos => Real.exp (-(lam * ‖v'‖ ^ 2))) =
      fun v' : Pos => Real.exp ((-lam) * ‖v'‖ ^ 2) := by
    funext w
    congr 1
    ring
  rw [hslap, VPFPChaos.Hierarchy.gauss_lap (-lam) v]
  have hexp : Real.exp ((-lam) * ‖v‖ ^ 2) = Real.exp (-(lam * ‖v‖ ^ 2)) := by
    congr 1
    ring
  rw [hexp]
  have harg : 6 * (-lam) + 4 * (-lam) ^ 2 * ‖v‖ ^ 2 =
      4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam := by ring
  rw [harg]
  simp only [trkA4_w]
  ring

/-- **Adjoint weight identity.**  The explicit coefficient `trkA4_LstarW` equals the
integration-by-parts expression `-v·∇_x w - E_s(x)·∇_v w + ν Δ_v w`. -/
theorem trkA4_LstarW_eq_adjoint {m lam ν : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (E : ℝ → Pos → Pos) (s : ℝ) (z : Phase) :
    trkA4_LstarW m lam ν E s z =
      - inner ℝ z.2 (gradient (fun x : Pos => trkA4_w m lam (x, z.2)) z.1)
        - inner ℝ (E s z.1) (gradient (fun v : Pos => trkA4_w m lam (z.1, v)) z.2)
        + ν * Laplacian.laplacian (fun v : Pos => trkA4_w m lam (z.1, v)) z.2 := by
  set x : Pos := z.1
  set v : Pos := z.2
  have hq : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hf_nn : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(m / 2)) := Real.rpow_nonneg hq.le _
  have hg_nn : 0 ≤ Real.exp (-(lam * ‖v‖ ^ 2)) := (Real.exp_pos _).le
  -- gradient in `x`
  have hgx : inner ℝ v (gradient (fun x' : Pos => trkA4_w m lam (x', v)) x) =
      (Real.exp (-(lam * ‖v‖ ^ 2)) *
        (2 * (-(m / 2)) * (1 + ‖x‖ ^ 2) ^ (-(m / 2) - 1))) * inner ℝ v x := by
    have hcomm : inner ℝ v (gradient (fun x' : Pos => trkA4_w m lam (x', v)) x) =
        inner ℝ (gradient (fun x' : Pos => trkA4_w m lam (x', v)) x) v :=
      real_inner_comm _ _
    rw [hcomm]
    rw [inner_gradient_left]
    rw [trkA4_fderiv_w_fst m lam x v v]
    have hg := trkA4_gradient_one_add_norm_sq_rpow (-(m / 2)) x
    have : fderiv ℝ (fun x' : Pos => (1 + ‖x'‖ ^ 2) ^ (-(m / 2))) x v =
        inner ℝ (gradient (fun x' : Pos => (1 + ‖x'‖ ^ 2) ^ (-(m / 2))) x) v :=
      (inner_gradient_left).symm
    rw [this, hg]
    simp only [real_inner_smul_left, smul_eq_mul]
    rw [real_inner_comm x v]
    ring
  -- gradient in `v`
  have hgv : inner ℝ (E s x) (gradient (fun v' : Pos => trkA4_w m lam (x, v')) v) =
      ((1 + ‖x‖ ^ 2) ^ (-(m / 2)) *
        (-2 * lam * Real.exp (-(lam * ‖v‖ ^ 2)))) * inner ℝ (E s x) v := by
    have hcomm : inner ℝ (E s x) (gradient (fun v' : Pos => trkA4_w m lam (x, v')) v) =
        inner ℝ (gradient (fun v' : Pos => trkA4_w m lam (x, v')) v) (E s x) :=
      real_inner_comm _ _
    rw [hcomm]
    rw [inner_gradient_left]
    rw [trkA4_fderiv_w_snd m lam x v (E s x)]
    have hg := trkA4_gradient_exp_neg_mul_norm_sq lam v
    have : fderiv ℝ (fun v' : Pos => Real.exp (-(lam * ‖v'‖ ^ 2))) v (E s x) =
        inner ℝ (gradient (fun v' : Pos => Real.exp (-(lam * ‖v'‖ ^ 2))) v) (E s x) :=
      (inner_gradient_left).symm
    rw [this, hg]
    simp only [real_inner_smul_left, smul_eq_mul]
    rw [real_inner_comm v (E s x)]
    ring
  -- rewrite the first term using `q⁻¹`
  have hpow_sub : (1 + ‖x‖ ^ 2) ^ (-(m / 2) - 1) =
      (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * (1 + ‖x‖ ^ 2)⁻¹ := by
    have h1 : (1 + ‖x‖ ^ 2) ^ (-(m / 2) - 1) =
        (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hq]
      congr 1
    rw [h1, Real.rpow_neg_one]
  have hwx : (1 + ‖x‖ ^ 2) ^ (-(m / 2) - 1) * Real.exp (-(lam * ‖v‖ ^ 2)) =
      (1 + ‖x‖ ^ 2)⁻¹ * trkA4_w m lam (x, v) := by
    rw [hpow_sub]
    simp [trkA4_w]
    ring
  have hgv_coeff : (1 + ‖x‖ ^ 2) ^ (-(m / 2)) *
        (-2 * lam * Real.exp (-(lam * ‖v‖ ^ 2))) =
      (-2 * lam) * trkA4_w m lam (x, v) := by
    simp [trkA4_w]
    ring
  have hlap := trkA4_laplacian_w_snd m lam x v
  -- assemble
  have hterm_x : - inner ℝ v (gradient (fun x' : Pos => trkA4_w m lam (x', v)) x) =
      m * inner ℝ v x / (1 + ‖x‖ ^ 2) * trkA4_w m lam (x, v) := by
    rw [hgx]
    have hcoef : Real.exp (-(lam * ‖v‖ ^ 2)) *
          (2 * (-(m / 2)) * (1 + ‖x‖ ^ 2) ^ (-(m / 2) - 1)) =
        -m * ((1 + ‖x‖ ^ 2) ^ (-(m / 2) - 1) * Real.exp (-(lam * ‖v‖ ^ 2))) := by
      ring
    rw [hcoef, hwx]
    field_simp [hq.ne']
  have hterm_v : inner ℝ (E s x) (gradient (fun v' : Pos => trkA4_w m lam (x, v')) v) =
      -(2 * lam * inner ℝ (E s x) v * trkA4_w m lam (x, v)) := by
    rw [hgv, hgv_coeff]
    ring
  have hterm_lap : ν * Laplacian.laplacian (fun v' : Pos => trkA4_w m lam (x, v')) v =
      ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam) * trkA4_w m lam (x, v) := by
    rw [hlap]
    ring
  rw [hterm_x, hterm_v, hterm_lap]
  unfold trkA4_LstarW
  simp [x, v]
  ring

end VPFPChaos.Tracking.A4
