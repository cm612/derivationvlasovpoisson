module

public import RieszChaos.ProofsB.SoftReverse.RvsGauOne
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Expansion of `⟪y, T y⟫` in an orthonormal eigenbasis of `T`. -/
lemma rvs_eig_quad {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (T : E →ₗ[ℝ] E) (lam : Fin m → ℝ)
    (hT : ∀ i, T (b i) = lam i • b i) (x : Fin m → ℝ) :
    ⟪∑ i, x i • b i, T (∑ i, x i • b i)⟫ = ∑ i, lam i * x i ^ 2 := by
  have hT' : T (∑ i, x i • b i) = ∑ i, (x i * lam i) • b i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT i, smul_smul]
  rw [hT']
  have hon := orthonormal_iff_ite.mp b.orthonormal
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hon]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Gaussian expectation of `exp(-(1/2)⟪y,Ty⟫ + ⟪c,y⟫)` in an orthonormal eigenbasis. -/
lemma rvs_gauss_quad_int {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (T : E →ₗ[ℝ] E)
    (lam : Fin m → ℝ) (hT : ∀ i, T (b i) = lam i • b i) (hlam : ∀ i, -1 < lam i) (c : E) :
    ∫ y, rexp (-(1 / 2) * ⟪y, T y⟫ + ⟪c, y⟫) ∂(stdGaussian E)
      = ∏ i, ((1 + lam i) ^ (-(1 / 2) : ℝ) * rexp (⟪c, b i⟫ ^ 2 / (2 * (1 + lam i)))) := by
  have hexp : ∀ x : Fin m → ℝ,
      rexp (-(1 / 2) * ⟪∑ i, x i • b i, T (∑ i, x i • b i)⟫ + ⟪c, ∑ i, x i • b i⟫)
        = ∏ i, rexp (-(lam i / 2) * x i ^ 2 + ⟪c, b i⟫ * x i) := by
    intro x
    rw [← Real.exp_sum, rvs_eig_quad b T lam hT x]
    congr 1
    have h1 : ⟪c, ∑ i, x i • b i⟫ = ∑ i, ⟪c, b i⟫ * x i := by
      simp only [inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [hexp]
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => rexp (-(lam i / 2) * t ^ 2 + ⟪c, b i⟫ * t))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact rvs_gauss_one_dim (lam i) (⟪c, b i⟫) (hlam i)

end RieszChaos.ProofsB
