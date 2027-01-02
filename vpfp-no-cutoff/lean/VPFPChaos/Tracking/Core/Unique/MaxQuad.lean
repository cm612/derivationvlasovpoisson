module

public import VPFPChaos.Tracking.Core.Unique.MaxAux
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Quadratic facts for the maximum principle

* `trkCU_fderiv_normsq`, `trkCU_lap_normsq`: the first derivative and the velocity Laplacian
  of `v ↦ ‖v‖²` on `Pos = ℝ³` (the Laplacian is `6`).
* `trkCU_first_order`: if `f - c‖·‖² - k` has a local maximum at `x₀`, then `∇f(x₀)·e = 2c⟪x₀,e⟫`.
* `trkCU_lap_slice`: under the same hypothesis, `Δf(x₀) ≤ 6c`.
* `trkCU_ineq`: the quadratic inequality `2⟪x,v⟫ + 2⟪E,v⟫ + 6ν ≤ (9 + C₀²)(1 + ‖x‖² + ‖v‖²)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open scoped InnerProductSpace

/-- The gradient-type derivative of `v ↦ ‖v‖²`. -/
theorem trkCU_fderiv_normsq (v : Pos) :
    fderiv ℝ (fun x : Pos => ‖x‖ ^ 2) v = 2 • innerSL ℝ v :=
  (hasStrictFDerivAt_norm_sq v).hasFDerivAt.fderiv

/-- The second derivative of `v ↦ ‖v‖²` is the constant `2 ⟪·,·⟫`. -/
theorem trkCU_fderiv_fderiv_normsq (v : Pos) :
    fderiv ℝ (fderiv ℝ (fun x : Pos => ‖x‖ ^ 2)) v = 2 • innerSL ℝ := by
  have h : fderiv ℝ (fun x : Pos => ‖x‖ ^ 2) = fun x => 2 • innerSL ℝ x :=
    funext trkCU_fderiv_normsq
  rw [h]
  exact ContinuousLinearMap.fderiv (2 • innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)

/-- The second derivative of `‖·‖²` on two vectors is `2⟪m,n⟫`. -/
theorem trkCU_fderiv_fderiv_normsq_apply (v m n : Pos) :
    fderiv ℝ (fderiv ℝ (fun x : Pos => ‖x‖ ^ 2)) v m n = 2 * inner ℝ m n := by
  rw [trkCU_fderiv_fderiv_normsq]
  simp
  rfl

/-- The velocity Laplacian of `‖·‖²` on `ℝ³` is `6`. -/
theorem trkCU_lap_normsq (v : Pos) : Laplacian.laplacian (fun x : Pos => ‖x‖ ^ 2) v = 6 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [iteratedFDeriv_two_apply, trkCU_fderiv_fderiv_normsq_apply, Fin.sum_univ_three] <;> norm_num

/-- First-order condition: if `f - c‖·‖² - k` has a local maximum at `x₀`, then the
derivative of `f` at `x₀` in the direction `e` is `2c⟪x₀,e⟫`. -/
theorem trkCU_first_order {f : Pos → ℝ} {c k : ℝ} {x₀ : Pos} (hf : DifferentiableAt ℝ f x₀)
    (hmax : IsLocalMax (fun x => f x - c * ‖x‖ ^ 2 - k) x₀) (e : Pos) :
    fderiv ℝ f x₀ e = c * (2 * inner ℝ x₀ e) := by
  have hg : HasFDerivAt (fun x => f x - c * ‖x‖ ^ 2 - k)
      (fderiv ℝ f x₀ - c • (2 • innerSL ℝ x₀)) x₀ :=
    (hf.hasFDerivAt.sub ((hasStrictFDerivAt_norm_sq x₀).hasFDerivAt.const_mul c)).sub_const k
  have h0 := hmax.hasFDerivAt_eq_zero hg
  have h3 := congrArg (fun L : Pos →L[ℝ] ℝ => L e) h0
  simp [innerSL_apply_apply] at h3
  linarith

/-- Laplacian bound: if `f - c‖·‖² - k` has a local maximum at `x₀`, then `Δf(x₀) ≤ 6c`. -/
theorem trkCU_lap_slice {f : Pos → ℝ} {c k : ℝ} {x₀ : Pos} (hf : ContDiff ℝ 2 f)
    (hmax : IsLocalMax (fun x => f x - c * ‖x‖ ^ 2 - k) x₀) :
    Laplacian.laplacian f x₀ ≤ 6 * c := by
  have hq : ContDiff ℝ 2 (fun x : Pos => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hA : ContDiffAt ℝ 2 (c • fun x : Pos => ‖x‖ ^ 2) x₀ := (hq.contDiffAt).const_smul c
  have hg : ContDiff ℝ 2 (fun x => f x - c * ‖x‖ ^ 2 - k) :=
    ((hf.sub (contDiff_const.mul hq)).sub contDiff_const)
  have hle := trkCU_laplacian_nonpos hg hmax
  have hfun : (fun x => f x - c * ‖x‖ ^ 2 - k)
      = (f - c • fun y : Pos => ‖y‖ ^ 2) - fun _ => k := by
    funext x
    simp [smul_eq_mul]
  have hA1 : ContDiffAt ℝ 2 (f - c • fun y : Pos => ‖y‖ ^ 2) x₀ := hf.contDiffAt.sub hA
  have hlin : Laplacian.laplacian (fun x => f x - c * ‖x‖ ^ 2 - k) x₀
      = Laplacian.laplacian f x₀ - c * 6 := by
    rw [hfun, ContDiffAt.laplacian_sub hA1 contDiffAt_const,
      ContDiffAt.laplacian_sub hf.contDiffAt hA, InnerProductSpace.laplacian_const, InnerProductSpace.laplacian_smul c hq.contDiffAt,
      trkCU_lap_normsq]
    simp [smul_eq_mul]
  linarith

/-- The quadratic inequality used at an interior maximum. -/
theorem trkCU_ineq (C₀ ν : ℝ) (x v E : Pos) (hν1 : ν ≤ 1) (hE : ‖E‖ ≤ C₀) :
    2 * inner ℝ x v + 2 * inner ℝ E v + 6 * ν ≤ (9 + C₀ ^ 2) * (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) := by
  have h1 : inner ℝ x v ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
  have h2 : inner ℝ E v ≤ C₀ * ‖v‖ :=
    (real_inner_le_norm E v).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg v))
  have hx := norm_nonneg x
  have hv := norm_nonneg v
  have hC : 0 ≤ C₀ := (norm_nonneg E).trans hE
  have h3 : 2 * ‖x‖ * ‖v‖ ≤ ‖x‖ ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖v‖)]
  have h4 : 2 * C₀ * ‖v‖ ≤ ‖v‖ ^ 2 + C₀ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - C₀)]
  have h5 : (9 + C₀ ^ 2) * (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ≥ ‖x‖ ^ 2 + 2 * ‖v‖ ^ 2 + C₀ ^ 2 + 6 := by
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖v‖, sq_nonneg C₀, mul_nonneg (sq_nonneg C₀) (sq_nonneg ‖x‖),
      mul_nonneg (sq_nonneg C₀) (sq_nonneg ‖v‖)]
  nlinarith

end VPFPChaos.Tracking.Core
