module

public import RieszChaos.Proofs.GaussianMGF
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Diagonal finite-dimensional Gaussian quadratic tails

For independent standard normal coordinates `ξ_0, …, ξ_{l-1}` and real
coefficients `λ_i`, the weighted quadratic chaos
`X = ∑_i λ_i (ξ_i² - 1)` has the exponential moment bound
`E exp(b X) ≤ exp(2 b² ∑_i λ_i²)` for `|b λ_i| ≤ 1/4`, immediate from
`gaussian_quadratic_mgf_bound_proof` and the product structure of
`Measure.pi`.  Markov's inequality then gives both tails.

This is the diagonal Gaussian tail step of TeX 2383–2386.  It is stated for
the diagonal product law; the orthogonal diagonalisation of a general
symmetric covariance matrix and the empirical-to-Gaussian replacement are
separate missing inputs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace RieszChaos.ProofsB

/-- The law of `l` independent standard real Gaussians on `Fin l → ℝ`. -/
noncomputable def stdNormalPi (l : ℕ) : Measure (Fin l → ℝ) :=
  Measure.pi (fun _ : Fin l => gaussianReal 0 1)

instance isProbabilityMeasure_stdNormalPi (l : ℕ) :
    IsProbabilityMeasure (stdNormalPi l) := by
  unfold stdNormalPi
  infer_instance

lemma integrable_exp_quadratic_gaussianReal {a : ℝ} (ha : |a| ≤ 1 / 4) :
    Integrable (fun x : ℝ => Real.exp (a * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  have ha' := abs_le.mp ha
  have hpos : 0 < (1 / 2 : ℝ) - a := by linarith
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [gaussianReal_of_var_ne_zero (μ := 0) hv]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun x => gaussianPDF_lt_top)]
  have hEq : (fun x : ℝ => Real.exp (a * (x ^ 2 - 1)) * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a) *
        Real.exp (-((1 / 2 : ℝ) - a) * x ^ 2) := by
    funext x
    rw [toReal_gaussianPDF]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm (Real.exp (a * (x ^ 2 - 1))), mul_assoc, ← Real.exp_add,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hEq]
  exact ((integrable_exp_neg_mul_sq hpos).const_mul _)

/-- Exponential moment bound for a diagonal quadratic chaos of independent
standard normal coordinates. -/
theorem gaussian_weighted_sq_sum_mgf_bound {l : ℕ} (lam : Fin l → ℝ) {b : ℝ}
    (hb : ∀ i : Fin l, |b * lam i| ≤ 1 / 4) :
    (∫ x : Fin l → ℝ,
        Real.exp (b * ∑ i : Fin l, lam i * (x i ^ 2 - 1)) ∂(stdNormalPi l)) ≤
      Real.exp (2 * b ^ 2 * ∑ i : Fin l, (lam i) ^ 2) := by
  classical
  let g : Fin l → ℝ → ℝ := fun i t => Real.exp ((b * lam i) * (t ^ 2 - 1))
  have hgi : ∀ i : Fin l, Integrable (g i) (gaussianReal 0 1) := by
    intro i
    simpa [g] using integrable_exp_quadratic_gaussianReal (hb i)
  have hgmeas : ∀ i : Fin l, Measurable (g i) := by
    intro i
    exact Real.measurable_exp.comp
      (measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const))
  have hprod_int : Integrable (fun x : Fin l → ℝ => ∏ i : Fin l, g i (x i))
      (stdNormalPi l) := by
    unfold stdNormalPi
    exact Integrable.fintype_prod (fun i => hgi i)
  have hEqfun : (fun x : Fin l → ℝ =>
        Real.exp (b * ∑ i : Fin l, lam i * (x i ^ 2 - 1))) =
      fun x : Fin l → ℝ => ∏ i : Fin l, g i (x i) := by
    funext x
    rw [Finset.mul_sum, Real.exp_sum]
    congr 1 with i
    rw [show b * (lam i * (x i ^ 2 - 1)) = (b * lam i) * (x i ^ 2 - 1) by ring]
  rw [hEqfun]
  unfold stdNormalPi at hprod_int ⊢
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin l => gaussianReal 0 1)
    (f := fun i => g i)]
  have hprod : (∏ i : Fin l, ∫ t : ℝ, g i t ∂(gaussianReal 0 1)) ≤
      ∏ i : Fin l, Real.exp (2 * (b * lam i) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact integral_nonneg fun t => (Real.exp_pos _).le
    · simpa [g] using Proofs.gaussian_quadratic_mgf_bound_proof (b * lam i) (hb i)
  calc (∏ i : Fin l, ∫ t : ℝ, g i t ∂(gaussianReal 0 1))
      ≤ ∏ i : Fin l, Real.exp (2 * (b * lam i) ^ 2) := hprod
    _ = Real.exp (∑ i : Fin l, 2 * (b * lam i) ^ 2) := by
        rw [Real.exp_sum]
    _ = Real.exp (2 * b ^ 2 * ∑ i : Fin l, (lam i) ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Upper tail of a diagonal Gaussian quadratic chaos. -/
theorem gaussian_weighted_sq_sum_upper_tail {l : ℕ} (lam : Fin l → ℝ)
    {b δ : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i : Fin l, |b * lam i| ≤ 1 / 4) :
    (stdNormalPi l).real
        {x : Fin l → ℝ | δ ≤ ∑ i : Fin l, lam i * (x i ^ 2 - 1)} ≤
      Real.exp (-(b * δ) + 2 * b ^ 2 * ∑ i : Fin l, (lam i) ^ 2) := by
  classical
  let X : (Fin l → ℝ) → ℝ := fun x => ∑ i : Fin l, lam i * (x i ^ 2 - 1)
  have hXmeas : Measurable X := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub measurable_const)
  have hgmeas : Measurable
      (fun x : Fin l → ℝ => Real.exp (b * ∑ i : Fin l, lam i * (x i ^ 2 - 1))) := by
    exact Real.measurable_exp.comp (measurable_const.mul hXmeas)
  have hInt : Integrable
      (fun x : Fin l → ℝ => Real.exp (b * ∑ i : Fin l, lam i * (x i ^ 2 - 1)))
      (stdNormalPi l) := by
    classical
    let g : Fin l → ℝ → ℝ := fun i t => Real.exp ((b * lam i) * (t ^ 2 - 1))
    have hgi : ∀ i : Fin l, Integrable (g i) (gaussianReal 0 1) := by
      intro i
      simpa [g] using integrable_exp_quadratic_gaussianReal (hb i)
    have hprod_int : Integrable (fun x : Fin l → ℝ => ∏ i : Fin l, g i (x i))
        (stdNormalPi l) := by
      unfold stdNormalPi
      exact Integrable.fintype_prod (fun i => hgi i)
    have hEqfun : (fun x : Fin l → ℝ =>
          Real.exp (b * ∑ i : Fin l, lam i * (x i ^ 2 - 1))) =
        fun x : Fin l → ℝ => ∏ i : Fin l, g i (x i) := by
      funext x
      rw [Finset.mul_sum, Real.exp_sum]
      congr 1 with i
      rw [show b * (lam i * (x i ^ 2 - 1)) = (b * lam i) * (x i ^ 2 - 1) by ring]
    rw [hEqfun]
    exact hprod_int
  have hmarkov := measure_ge_le_exp_mul_mgf (X := X) δ hb0 hInt
  have hmgf := gaussian_weighted_sq_sum_mgf_bound lam hb
  have hmgf' : mgf X (stdNormalPi l) b =
      ∫ x : Fin l → ℝ,
        Real.exp (b * ∑ i : Fin l, lam i * (x i ^ 2 - 1)) ∂(stdNormalPi l) := rfl
  calc (stdNormalPi l).real {x : Fin l → ℝ | δ ≤ ∑ i : Fin l, lam i * (x i ^ 2 - 1)}
      = (stdNormalPi l).real {x | δ ≤ X x} := rfl
    _ ≤ Real.exp (-b * δ) * mgf X (stdNormalPi l) b := hmarkov
    _ ≤ Real.exp (-b * δ) *
          Real.exp (2 * b ^ 2 * ∑ i : Fin l, (lam i) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (by simpa [hmgf'] using hmgf) (Real.exp_pos _).le
    _ = Real.exp (-(b * δ) + 2 * b ^ 2 * ∑ i : Fin l, (lam i) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Lower tail of a diagonal Gaussian quadratic chaos. -/
theorem gaussian_weighted_sq_sum_lower_tail {l : ℕ} (lam : Fin l → ℝ)
    {b δ : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i : Fin l, |b * lam i| ≤ 1 / 4) :
    (stdNormalPi l).real
        {x : Fin l → ℝ | ∑ i : Fin l, lam i * (x i ^ 2 - 1) ≤ -δ} ≤
      Real.exp (-(b * δ) + 2 * b ^ 2 * ∑ i : Fin l, (lam i) ^ 2) := by
  classical
  have hneg : ∀ i : Fin l, |b * (-lam i)| ≤ 1 / 4 := by
    intro i
    simpa [neg_mul] using hb i
  have h := gaussian_weighted_sq_sum_upper_tail (fun i => -lam i) (δ := δ) hb0 hneg
  have hset : {x : Fin l → ℝ | ∑ i : Fin l, lam i * (x i ^ 2 - 1) ≤ -δ} =
      {x : Fin l → ℝ | δ ≤ ∑ i : Fin l, (-lam i) * (x i ^ 2 - 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hsum : (∑ i : Fin l, (-lam i) * (x i ^ 2 - 1)) =
        -(∑ i : Fin l, lam i * (x i ^ 2 - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    constructor <;> intro hx <;> linarith
  rw [hset]
  have hsq : (∑ i : Fin l, (-lam i) ^ 2) = ∑ i : Fin l, (lam i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  simpa [hsq] using h

end RieszChaos.ProofsB
