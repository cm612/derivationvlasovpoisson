module

public import RieszChaos.ProofsB.SoftReverse.RvsGauCplx1
public import RieszChaos.ProofsB.SoftReverse.RvsGauMain
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Trace of a linear map diagonal in an orthonormal basis. -/
lemma rvs_trace_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (S : E →ₗ[ℝ] E)
    (mu : Fin m → ℝ) (hS : ∀ i, S (b i) = mu i • b i) :
    LinearMap.trace ℝ E S = ∑ i, mu i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, ← Matrix.trace_diagonal (fun i => mu i)]
  congr 1
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hS, map_smul,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Complex Gaussian expectation of `exp(i s ⟪y,Ty⟫)` in an orthonormal eigenbasis. -/
lemma rvs_cgauss_core {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (T : RvsV m →ₗ[ℝ] RvsV m)
    (lam : Fin m → ℝ) (hT : ∀ i, T (b i) = lam i • b i) (s : ℝ) :
    ∫ y, cexp (((s * ⟪y, T y⟫ : ℝ) : ℂ) * I) ∂(stdGaussian (RvsV m))
      = ∏ i, (1 - 2 * ((s * lam i : ℝ) : ℂ) * I) ^ (-(1 / 2 : ℂ)) := by
  have hexp : ∀ x : Fin m → ℝ,
      cexp (((s * ⟪∑ i, x i • b i, T (∑ i, x i • b i)⟫ : ℝ) : ℂ) * I)
        = ∏ i, cexp (((s * lam i * x i ^ 2 : ℝ) : ℂ) * I) := by
    intro x
    rw [rvs_eig_quad b T lam hT x, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [hexp]
  rw [integral_fintype_prod_eq_prod
    (fun i (t : ℝ) => cexp (((s * lam i * t ^ 2 : ℝ) : ℂ) * I))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact rvs_cgauss1 (s * lam i)

/-- The one-eigenvalue factor of the characteristic function of `rvsQuad`. -/
noncomputable def rvsCF (z : ℂ) : ℂ := cexp (-z / 2) * (1 - z) ^ (-(1 / 2 : ℂ))

/-- Characteristic function of `rvsQuad h` under the standard Gaussian, in an eigenbasis. -/
lemma rvs_charFun_quad {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (t : ℝ) :
    charFun ((stdGaussian (RvsV m)).map (rvsQuad h)) t
      = ∏ i, rvsCF (((t * lam i : ℝ) : ℂ) * I) := by
  have hT : ∀ i, h.toLinearMap (b i) = lam i • b i := fun i => hb i
  have htr : LinearMap.trace ℝ (RvsV m) h.toLinearMap = ∑ i, lam i :=
    rvs_trace_diag b h.toLinearMap lam hT
  have hmeas : Measurable (rvsQuad h) := Continuous.measurable (by unfold rvsQuad; fun_prop)
  rw [charFun_apply_real, integral_map hmeas.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have hpt : ∀ y : RvsV m, cexp ((t : ℂ) * ((rvsQuad h y : ℝ) : ℂ) * I)
      = cexp (((-(t / 2) * ∑ i, lam i : ℝ) : ℂ) * I)
        * cexp (((t / 2 * ⟪y, h y⟫ : ℝ) : ℂ) * I) := by
    intro y
    rw [← Complex.exp_add, rvsQuad, htr]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hcore := rvs_cgauss_core b h.toLinearMap lam hT (t / 2)
  simp only [ContinuousLinearMap.coe_coe] at hcore
  rw [hcore]
  have hsum : cexp (((-(t / 2) * ∑ i, lam i : ℝ) : ℂ) * I)
      = ∏ i, cexp (((-(t / 2) * lam i : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold rvsCF
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

end RieszChaos.ProofsB
