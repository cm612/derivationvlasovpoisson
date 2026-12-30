module

public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Integrability of `exp(-(λ/2)x² + bx)` under `N(0,1)`, for `λ > -1`. -/
lemma rvs_integrable_gauss1 (lam b : ℝ) (hl : -1 < lam) :
    Integrable (fun x : ℝ => rexp (-(lam / 2) * x ^ 2 + b * x)) (gaussianReal 0 1) := by
  have hc : 0 < 1 + lam := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun x => gaussianPDF_lt_top)]
  have hfun : (fun x : ℝ => rexp (-(lam / 2) * x ^ 2 + b * x) * (gaussianPDF 0 1 x).toReal)
      = fun x : ℝ => (√(2 * π))⁻¹ * rexp (-((1 + lam) / 2) * x ^ 2 + b * x) := by
    funext x
    rw [toReal_gaussianPDF, rvs_gaussianPDFReal_std]
    have e : rexp (-(lam / 2) * x ^ 2 + b * x) * rexp (-(x ^ 2) / 2)
        = rexp (-((1 + lam) / 2) * x ^ 2 + b * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination (√(2 * π))⁻¹ * e
  show Integrable (fun x : ℝ => rexp (-(lam / 2) * x ^ 2 + b * x) * (gaussianPDF 0 1 x).toReal) volume
  rw [hfun]
  exact (rvs_integrable_exp_quad_volume (1 + lam) b hc).const_mul _

/-- Integrability of `exp(-(1/2)⟪y,Ty⟫ + ⟪c,y⟫)` under the standard Gaussian. -/
lemma rvs_integrable_quad_core {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ (RvsV m))
    (T : RvsV m →ₗ[ℝ] RvsV m) (lam : Fin m → ℝ) (hT : ∀ i, T (b i) = lam i • b i)
    (hl : ∀ i, -1 < lam i) (c : RvsV m) :
    Integrable (fun y : RvsV m => rexp (-(1 / 2) * ⟪y, T y⟫ + ⟪c, y⟫)) (stdGaussian (RvsV m)) := by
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
    integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))]
  simp only [Function.comp_def, hexp]
  exact Integrable.fintype_prod (fun i => rvs_integrable_gauss1 (lam i) (⟪c, b i⟫) (hl i))

/-- Integrability of the square-root Gaussian weight `exp(-(rvsM h + rvsQuad h y)/2)`. -/
lemma rvs_integrable_sqrt {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hl : ∀ i, -1 < lam i) :
    Integrable (fun y : RvsV m => rexp (-(rvsM h + rvsQuad h y) / 2)) (stdGaussian (RvsV m)) := by
  have hT : ∀ i, ((1 / 2 : ℝ) • h).toLinearMap (b i) = (1 / 2 * lam i) • b i := by
    intro i
    simp [hb, smul_smul]
  have hl' : ∀ i, -1 < 1 / 2 * lam i := fun i => by linarith [hl i]
  have key := rvs_integrable_quad_core b ((1 / 2 : ℝ) • h).toLinearMap (fun i => 1 / 2 * lam i)
    hT hl' 0
  simp only [ContinuousLinearMap.coe_coe, inner_zero_left, add_zero] at key
  have hfun : (fun y : RvsV m => rexp (-(rvsM h + rvsQuad h y) / 2))
      = fun y => (∏ i, (1 + lam i) ^ (1 / 4 : ℝ)) * rexp (-(1 / 2) * ⟪y, ((1 / 2 : ℝ) • h) y⟫) := by
    funext y
    exact rvs_sqrt_integrand h b lam hb hl y
  rw [hfun]
  exact key.const_mul _

/-- The moment `E exp(-(rvsM h + rvsQuad h y)/2) ≤ exp(-‖h‖²_HS/200)` for `|λᵢ| ≤ 1/8`. -/
lemma rvs_sqrt_moment {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 8) :
    ∫ y, rexp (-(rvsM h + rvsQuad h y) / 2) ∂(stdGaussian (RvsV m))
      ≤ rexp (-(rvsHS h) / 200) := by
  have hl : ∀ i, -1 < lam i := fun i => by linarith [abs_le.mp (hlam i)]
  have hT : ∀ i, ((1 / 2 : ℝ) • h).toLinearMap (b i) = (1 / 2 * lam i) • b i := by
    intro i
    simp [hb, smul_smul]
  have hl' : ∀ i, -1 < 1 / 2 * lam i := fun i => by linarith [hl i]
  have key := rvs_gauss_quad_int b ((1 / 2 : ℝ) • h).toLinearMap (fun i => 1 / 2 * lam i) hT hl' 0
  simp only [ContinuousLinearMap.coe_coe, inner_zero_left, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Real.exp_zero, mul_one] at key
  beta_reduce at key
  have hfun : (fun y : RvsV m => rexp (-(rvsM h + rvsQuad h y) / 2))
      = fun y => (∏ i, (1 + lam i) ^ (1 / 4 : ℝ)) * rexp (-(1 / 2) * ⟪y, ((1 / 2 : ℝ) • h) y⟫) := by
    funext y
    exact rvs_sqrt_integrand h b lam hb hl y
  rw [hfun, integral_const_mul, key, ← Finset.prod_mul_distrib, rvs_HS_eq h b lam hb]
  have hnn : ∀ i, (0 : ℝ) ≤ (1 + lam i) ^ (1 / 4 : ℝ) * (1 + 1 / 2 * lam i) ^ (-(1 / 2) : ℝ) := by
    intro i
    have := abs_le.mp (hlam i)
    have h1 : 0 < 1 + lam i := by linarith
    have h2 : 0 < 1 + 1 / 2 * lam i := by linarith
    positivity
  refine (Finset.prod_le_prod₀ (fun i _ => hnn i)
    (fun i _ => rvs_sqrt_factor (lam i) (hlam i))).trans (le_of_eq ?_)
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

end RieszChaos.ProofsB
