module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace ChaosF.S6
open Set Metric
open scoped RealInnerProductSpace

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "T" => X →L[ℝ] X

/-- The Jacobian determinant is smooth as a function of the linear map. -/
theorem frozen_det_contDiff : ContDiff ℝ ⊤ (fun A : T => A.det) := by
  classical
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have ht (i j : Fin 3) : ContDiff ℝ ⊤ (fun A : T => inner ℝ (b i) (A (b j))) :=
    ((innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ X (b j))).contDiff
  have he (A : T) : A.det =
      Matrix.det (Matrix.of (fun i j : Fin 3 => inner ℝ (b i) (A (b j)))) := by
    rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    simp only [Matrix.of_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,ContinuousLinearMap.coe_coe]
  simp only [he,Matrix.det_apply,Matrix.of_apply,Units.smul_def,zsmul_eq_mul]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  exact contDiff_prod fun i _ => ht (σ i) i

/-- On a fixed bounded set of derivatives, perturbing the derivative
perturbs the Jacobian by at most a fixed multiple of the error. -/
theorem frozen_det_lipschitz_on_ball (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B : T, ‖A‖ ≤ M → ‖B‖ ≤ M →
      |A.det-B.det| ≤ K*‖A-B‖ := by
  let f (A : T) := A.det
  have hf : ContDiff ℝ ⊤ f := frozen_det_contDiff
  have hc : Continuous (fun A : T => ‖fderiv ℝ f A‖) := (hf.continuous_fderiv (by simp)).norm
  obtain ⟨K,hK⟩ := ((isCompact_closedBall (0:T) M).image hc).bddAbove
  refine ⟨max 0 K,le_max_left _ _,?_⟩
  intro A B hA hB
  have hbound (C : T) (hC : C ∈ closedBall (0:T) M) :
      ‖fderiv ℝ f C‖ ≤ max 0 K := (hK ⟨C,hC,rfl⟩).trans (le_max_right _ _)
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := f) (s := closedBall (0:T) M) (x := B) (y := A) (C := max 0 K)
    (fun z _ => (hf.differentiable (by simp) z)) hbound (convex_closedBall _ _)
    (by simpa [mem_closedBall,dist_zero_right] using hB)
    (by simpa [mem_closedBall,dist_zero_right] using hA)
  simpa only [f,Real.norm_eq_abs] using hh

end ChaosF.S6
