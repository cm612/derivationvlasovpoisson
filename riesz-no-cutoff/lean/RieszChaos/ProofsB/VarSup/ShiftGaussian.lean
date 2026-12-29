module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

/-- Entrywise convergence of positive semidefinite covariance matrices implies weak
convergence of their centered Gaussian laws. -/
theorem varSup_shift_gaussian {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ℕ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (hS : ∀ n, (S n).PosSemidef) (hQ : Q.PosSemidef)
    (hlim : ∀ i j, Tendsto (fun n => S n i j) atTop (𝓝 (Q i j))) :
    Tendsto (fun n => (⟨multivariateGaussian (0 : EuclideanSpace ℝ ι) (S n),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι))) atTop
      (nhds (X := ProbabilityMeasure (EuclideanSpace ℝ ι))
        ⟨multivariateGaussian 0 Q, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro x
  change Tendsto (fun n => charFun (multivariateGaussian 0 (S n)) x)
    atTop (𝓝 (charFun (multivariateGaussian 0 Q) x))
  simp only [charFun_multivariateGaussian (hS _), charFun_multivariateGaussian hQ,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hquad : Tendsto (fun n => x ⬝ᵥ (S n) *ᵥ x) atTop (𝓝 (x ⬝ᵥ Q *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec]
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro j _
    exact (hlim i j).mul_const (x j)
  exact (hquad.ofReal.div_const 2).neg.cexp

/-- A centered finite-dimensional Gaussian law uniquely determines its positive
semidefinite covariance matrix. -/
theorem varSup_shift_gaussian_covariance_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {S Q : Matrix ι ι ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (h : multivariateGaussian (0 : EuclideanSpace ℝ ι) S =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) Q) : S = Q := by
  ext i j
  rw [← covariance_eval_multivariateGaussian (μ := 0) hS i j, h,
    covariance_eval_multivariateGaussian hQ i j]

end RieszChaos.ProofsB
