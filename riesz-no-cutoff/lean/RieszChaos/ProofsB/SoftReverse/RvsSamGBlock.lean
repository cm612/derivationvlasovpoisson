module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Complex
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Characteristic function of the scaled sum `c • Σ x_i` of `n` independent standard
Gaussians on `V`. -/
lemma rvs_samg_charFun_sum {m n : ℕ} (c : ℝ) (t : RvsV m) :
    charFun ((Measure.pi fun _ : Fin n => rvsGamma m).map (fun x => c • ∑ i, x i)) t
      = ∏ _i : Fin n, charFun (rvsGamma m) (c • t) := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have key : ∀ y : Fin n → RvsV m,
      Complex.exp (↑(inner ℝ (c • ∑ i, y i) t) * I)
        = ∏ i, Complex.exp (↑(inner ℝ (y i) (c • t)) * I) := by
    intro y
    rw [← Complex.exp_sum]
    congr 1
    rw [real_inner_smul_left, sum_inner]
    simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      real_inner_smul_right]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod (f := fun _ z => Complex.exp (↑(inner ℝ z (c • t)) * I))]
  rfl

/-- The normalised sum `(√n)⁻¹ • Σ x_i` of `n ≥ 1` independent standard Gaussians is standard
Gaussian. -/
lemma rvs_samg_sum {m n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n => rvsGamma m).map
      (fun x => (Real.sqrt (n : ℝ))⁻¹ • ∑ i, x i) = rvsGamma m := by
  apply Measure.ext_of_charFun
  funext t
  rw [rvs_samg_charFun_sum]
  simp only [rvsGamma, charFun_stdGaussian]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_natCast_mul]
  congr 1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hnorm : ‖(Real.sqrt (n : ℝ))⁻¹ • t‖ ^ 2 * n = ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, hsq]
    field_simp
  have hnorm' : ((‖(Real.sqrt (n : ℝ))⁻¹ • t‖ : ℝ) : ℂ) ^ 2 * (n : ℂ)
      = ((‖t‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  linear_combination (-1 / 2 : ℂ) * hnorm'

/-- Product of two independent normalised Gaussian block sums and one more, as a product
measure on `V × (V × V)`. -/
lemma rvs_samg_three {m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ((Measure.pi fun _ : Fin k => rvsGamma m).prod
        ((Measure.pi fun _ : Fin l => rvsGamma m).prod
          (Measure.pi fun _ : Fin l => rvsGamma m))).map
      (Prod.map (fun a : Fin k → RvsV m => (Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i)
        (Prod.map (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i)
          (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i)))
    = (rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m)) := by
  have hF : Measurable (fun a : Fin k → RvsV m => (Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i) := by
    fun_prop
  have hG : Measurable (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i) := by
    fun_prop
  rw [← Measure.map_prod_map _ _ hF (Measurable.prodMap hG hG),
    ← Measure.map_prod_map _ _ hG hG, rvs_samg_sum hk, rvs_samg_sum hl]

/-- Recombination identity for normalised sums: `(√(k+l))⁻¹ (Σa + Σb)` is the
`√p`, `√(1-p)` mixture of the two normalised sums, `p = k/(k+l)`. -/
lemma rvs_samg_combine {m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (a : Fin k → RvsV m)
    (b : Fin l → RvsV m) :
    (Real.sqrt ((k : ℝ) + l))⁻¹ • (∑ i, a i + ∑ i, b i)
      = Real.sqrt ((k : ℝ) / ((k : ℝ) + l)) • ((Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i)
        + Real.sqrt (1 - (k : ℝ) / ((k : ℝ) + l)) • ((Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hkl : (0 : ℝ) < (k : ℝ) + l := by positivity
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hk'
  have hsl : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.2 hl'
  have hskl : 0 < Real.sqrt ((k : ℝ) + l) := Real.sqrt_pos.2 hkl
  have s1 : Real.sqrt ((k : ℝ) / ((k : ℝ) + l)) * (Real.sqrt (k : ℝ))⁻¹
      = (Real.sqrt ((k : ℝ) + l))⁻¹ := by
    rw [Real.sqrt_div hk'.le]
    field_simp
  have hp : 1 - (k : ℝ) / ((k : ℝ) + l) = (l : ℝ) / ((k : ℝ) + l) := by
    field_simp
    ring
  have s2 : Real.sqrt (1 - (k : ℝ) / ((k : ℝ) + l)) * (Real.sqrt (l : ℝ))⁻¹
      = (Real.sqrt ((k : ℝ) + l))⁻¹ := by
    rw [hp, Real.sqrt_div hl'.le]
    field_simp
  simp only [smul_add, smul_smul, s1, s2]

end RieszChaos.ProofsB
