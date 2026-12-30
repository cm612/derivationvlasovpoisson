module

public import RieszChaos.ProofsB.SoftReverse.RvsGauDiag
public import RieszChaos.ProofsB.SoftReverse.RvsDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Determinant of a linear map diagonal in an orthonormal basis. -/
lemma rvs_det_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (S : E →ₗ[ℝ] E)
    (mu : Fin m → ℝ) (hS : ∀ i, S (b i) = mu i • b i) :
    LinearMap.det S = ∏ i, mu i := by
  rw [← LinearMap.det_toMatrix b.toBasis, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hS, map_smul,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- `exp (½ log ∏ xᵢ) = ∏ xᵢ^(1/2)` for positive `xᵢ`. -/
lemma rvs_exp_half_log_prod {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    rexp ((1 / 2) * Real.log (∏ i, x i)) = ∏ i, x i ^ (1 / 2 : ℝ) := by
  rw [Real.log_prod (fun i _ => (hx i).ne'), Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (hx i)]
  congr 1
  ring

/-- For a self-adjoint-type operator `S` with orthonormal eigenbasis `b` and eigenvalues
`mu` (`1 + mu i > 0`), the integrand of the Riesz-Gaussian identity is a constant times
`exp(-(1/2)⟪y, S y⟫)`. -/
lemma rvs_integrand_eq {m : ℕ} (S : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (mu : Fin m → ℝ)
    (hS : ∀ i, S (b i) = mu i • b i) (hmu : ∀ i, 0 < 1 + mu i) (y : RvsV m) :
    rexp (-rvsM S - rvsQuad S y)
      = (∏ i, (1 + mu i) ^ (1 / 2 : ℝ)) * rexp (-(1 / 2) * inner ℝ y (S y)) := by
  have hdet : LinearMap.det ((1 + S : RvsV m →L[ℝ] RvsV m).toLinearMap) = ∏ i, (1 + mu i) := by
    refine rvs_det_diag b _ (fun i => 1 + mu i) fun i => ?_
    simp [hS, add_smul]
  have hpos : ∀ i, 0 < 1 + mu i := hmu
  rw [← rvs_exp_half_log_prod (fun i => 1 + mu i) hpos, ← hdet, ← Real.exp_add]
  unfold rvsM rvsQuad
  congr 1
  ring

end RieszChaos.ProofsB
