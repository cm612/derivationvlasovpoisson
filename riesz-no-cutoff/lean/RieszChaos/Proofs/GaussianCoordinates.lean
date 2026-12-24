module

public import RieszChaos.Proofs.GaussianAffinityTest
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

abbrev Space (ell : ℕ) := EuclideanSpace ℝ (Fin ell)
abbrev Mat (ell : ℕ) := Matrix (Fin ell) (Fin ell) ℝ

noncomputable abbrev clm {ell : ℕ} (A : Mat ell) : Space ell →L[ℝ] Space ell :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) A

theorem gaussian_matrix_map {ell : ℕ} (S A : Mat ell) (hS : S.PosSemidef) :
    (multivariateGaussian (0:Space ell) S).map (clm A) =
      multivariateGaussian 0 (A*S*Aᴴ) := by
  have hT : (A*S*Aᴴ).PosSemidef := hS.mul_mul_conjTranspose_same A
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map,integral_id_multivariateGaussian,map_zero,integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  ext u v
  rw [covarianceBilin_map IsGaussian.memLp_two_id,covarianceBilin_multivariateGaussian hS,
    covarianceBilin_multivariateGaussian hT,←Matrix.inner_toEuclideanCLM,←Matrix.inner_toEuclideanCLM]
  have hstar : (clm A).adjoint = clm Aᴴ := by
    exact (map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell)) A).symm
  rw [hstar, map_mul,map_mul]
  change ⟪clm Aᴴ u,clm S (clm Aᴴ v)⟫_ℝ =
    ⟪u,clm A (clm S (clm Aᴴ v))⟫_ℝ
  rw [←hstar,(clm A).adjoint_inner_left]

theorem gaussian_diagonal_map {ell : ℕ} (v : Fin ell → ℝ≥0) :
    (multivariateGaussian (0 : Space ell) (Matrix.diagonal (fun i => (v i:ℝ)))).map
      (WithLp.ofLp : Space ell → (Fin ell → ℝ)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  let D := Matrix.diagonal (fun i => (v i:ℝ))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => NNReal.zero_le_coe)
  have h : (Measure.pi (fun i => gaussianReal 0 (v i))).map (WithLp.toLp 2) =
      multivariateGaussian (0:Space ell) D := by
    apply Measure.ext_of_charFun
    ext x
    rw [charFun_pi,charFun_multivariateGaussian hD]
    simp only [charFun_gaussianReal,Complex.ofReal_zero,zero_mul,zero_sub,inner_zero_right,
      ←Complex.exp_sum,Complex.ofReal_mul,Complex.ofReal_pow,Matrix.mulVec_diagonal]
    congr 1
    simp [dotProduct,Finset.sum_div,Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [D,Matrix.mulVec_diagonal]; ring
  rw [←h,Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show (WithLp.ofLp : Space ell → (Fin ell → ℝ)) ∘ WithLp.toLp 2 = id from rfl,Measure.map_id]

theorem translate_coordinate_map {ell : ℕ} (A S : Mat ell) (hS : S.PosSemidef)
    (v : Fin ell → ℝ≥0) (hv : A*S*Aᴴ = Matrix.diagonal (fun i => (v i:ℝ)))
    (z : Space ell) :
    ((multivariateGaussian (0:Space ell) S).map (fun x => x+z)).map
      (fun x => (clm A x).ofLp) =
      Measure.pi (fun i => gaussianReal (clm A z i) (v i)) := by
  have hdiag : (multivariateGaussian (0:Space ell) S).map (fun x => (clm A x).ofLp) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
    rw [show (fun x : Space ell => (clm A x).ofLp) = WithLp.ofLp ∘ clm A from rfl,
      ←Measure.map_map (by fun_prop) (by fun_prop),gaussian_matrix_map S A hS,hv,gaussian_diagonal_map]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : (fun x : Space ell => (clm A x).ofLp) ∘ (fun x => x+z) =
      (fun y : Fin ell → ℝ => fun i => y i+clm A z i) ∘ (fun x : Space ell => (clm A x).ofLp) := by
    funext x i; simp [Function.comp_def,map_add, Matrix.mulVec_add]
  rw [hfun,←Measure.map_map (by fun_prop) (by fun_prop),hdiag]
  rw [Measure.pi_map_pi (μ := fun i => gaussianReal 0 (v i)) (f := fun i y => y+clm A z i) (fun i => by fun_prop)]
  simp [gaussianReal_map_add_const]
  all_goals fun_prop


end RieszChaos.Proofs
