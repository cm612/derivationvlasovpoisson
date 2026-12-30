module

public import RieszChaos.ProofsB.SoftReverse.RvsGauMain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Hilbert-Schmidt norm squared `‖h‖_HS² = Σ_a ‖h e_a‖²` in the standard basis of `ℝ^m`. -/
noncomputable def rvsHS {m : ℕ} (S : RvsV m →L[ℝ] RvsV m) : ℝ :=
  ∑ a : Fin m, ‖S (EuclideanSpace.basisFun (Fin m) ℝ a)‖ ^ 2

/-- The Hilbert-Schmidt norm squared is `Σ μᵢ²` in any orthonormal eigenbasis, and it can be
computed in any orthonormal basis `e`. -/
lemma rvs_HS_eig {m : ℕ} (S : RvsV m →L[ℝ] RvsV m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m))
    (mu : Fin m → ℝ) (hS : ∀ i, S (b i) = mu i • b i) (e : OrthonormalBasis (Fin m) ℝ (RvsV m)) :
    ∑ a, ‖S (e a)‖ ^ 2 = ∑ i, mu i ^ 2 := by
  have hon := orthonormal_iff_ite.mp b.orthonormal
  have hcoef : ∀ a i, ⟪b i, S (e a)⟫ = mu i * ⟪b i, e a⟫ := by
    intro a i
    conv_lhs => rw [← b.sum_repr' (e a)]
    simp only [map_sum, map_smul, hS, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hsq : ∀ i, ∑ a, ⟪b i, e a⟫ ^ 2 = 1 := by
    intro i
    have h1 := e.sum_sq_norm_inner_right (b i)
    have h2 : ∀ a, ⟪b i, e a⟫ ^ 2 = ‖⟪e a, b i⟫‖ ^ 2 := fun a => by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    simp only [h2]
    rw [h1, b.norm_eq_one i, one_pow]
  calc ∑ a, ‖S (e a)‖ ^ 2 = ∑ a, ∑ i, mu i ^ 2 * ⟪b i, e a⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← b.sum_sq_norm_inner_right (S (e a))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoef, Real.norm_eq_abs, sq_abs, mul_pow]
    _ = ∑ i, ∑ a, mu i ^ 2 * ⟪b i, e a⟫ ^ 2 := Finset.sum_comm
    _ = ∑ i, mu i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, hsq i, mul_one]

/-- Hilbert-Schmidt norm in terms of an eigenbasis. -/
lemma rvs_HS_eq {m : ℕ} (S : RvsV m →L[ℝ] RvsV m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m))
    (mu : Fin m → ℝ) (hS : ∀ i, S (b i) = mu i • b i) : rvsHS S = ∑ i, mu i ^ 2 :=
  rvs_HS_eig S b mu hS (EuclideanSpace.basisFun (Fin m) ℝ)

/-- Upper bound `log(1+x) ≤ x - x²/3` for `|x| ≤ 1/7`. -/
lemma rvs_log_upper (x : ℝ) (hx : |x| ≤ 1 / 7) : Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 2 / 6 := by
  have hlt : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  have hE : |-x| ^ (2 + 1) / (1 - |-x|) ≤ x ^ 2 / 6 := by
    rw [abs_neg, div_le_iff₀ (by linarith)]
    have hx2 : |x| ^ 3 ≤ x ^ 2 / 7 := by
      have : |x| ^ 3 = |x| * x ^ 2 := by rw [← sq_abs x]; ring
      rw [this]
      nlinarith [sq_nonneg x, abs_nonneg x]
    nlinarith [sq_nonneg x, abs_nonneg x]
  have h2 := abs_le.mp (le_trans h hE)
  norm_num [Finset.sum_range_succ] at h2
  linarith [h2.2]

/-- Lower bound `log(1+4x) ≥ 4x - 8x² - (64/3) x²` for `|x| ≤ 1/7`. -/
lemma rvs_log_lower4 (x : ℝ) (hx : |x| ≤ 1 / 7) :
    4 * x - 8 * x ^ 2 - (64 / 3) * x ^ 2 ≤ Real.log (1 + 4 * x) := by
  have hlt : |-(4 * x)| < 1 := by
    rw [abs_neg, abs_mul]; norm_num; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  have hE : |-(4 * x)| ^ (2 + 1) / (1 - |-(4 * x)|) ≤ (64 / 3) * x ^ 2 := by
    rw [abs_neg, abs_mul, div_le_iff₀ (by norm_num; linarith)]
    have hx2 : |x| ^ 3 ≤ x ^ 2 / 7 := by
      have : |x| ^ 3 = |x| * x ^ 2 := by rw [← sq_abs x]; ring
      rw [this]
      nlinarith [sq_nonneg x, abs_nonneg x]
    norm_num
    nlinarith [sq_nonneg x, abs_nonneg x]
  have h2 := abs_le.mp (le_trans h hE)
  norm_num [Finset.sum_range_succ] at h2
  linarith [h2.1]

/-- Per-eigenvalue bound `2 log(1+x) - (1/2) log(1+4x) ≤ 25 x²` for `|x| ≤ 1/7`. -/
lemma rvs_a_bound (x : ℝ) (hx : |x| ≤ 1 / 7) :
    2 * Real.log (1 + x) - 1 / 2 * Real.log (1 + 4 * x) ≤ 25 * x ^ 2 := by
  have hA := rvs_log_upper x hx
  have hB := rvs_log_lower4 x hx
  nlinarith [sq_nonneg x]

/-- Fourth moment in an orthonormal eigenbasis: `∫ (e^{-rvsM S - rvsQuad S y})⁴ dγ = ∏ exp(a μᵢ)`,
`a x = 2 log(1+x) - (1/2) log(1+4x)`. -/
lemma rvs_fourth_eig {m : ℕ} (S : RvsV m →L[ℝ] RvsV m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m))
    (mu : Fin m → ℝ) (hS : ∀ i, S (b i) = mu i • b i) (hmu : ∀ i, |mu i| ≤ 1 / 7) :
    ∫ y, (rexp (-rvsM S - rvsQuad S y)) ^ 4 ∂(stdGaussian (RvsV m))
      = ∏ i, rexp (2 * Real.log (1 + mu i) - 1 / 2 * Real.log (1 + 4 * mu i)) := by
  have hpos : ∀ i, 0 < 1 + mu i := fun i => by
    have := abs_le.mp (hmu i)
    linarith [this.1]
  have hpos4 : ∀ i, 0 < 1 + 4 * mu i := fun i => by
    have := abs_le.mp (hmu i)
    linarith [this.1]
  have hS4 : ∀ i, ((4:ℝ) • S).toLinearMap (b i) = (4 * mu i) • b i := fun i => by
    rw [show ((4:ℝ) • S).toLinearMap (b i) = (4:ℝ) • S (b i) by simp, hS i, smul_smul]
  have hl4 : ∀ i, -1 < 4 * mu i := fun i => by linarith [hpos4 i]
  have key := rvs_gauss_quad_int b ((4:ℝ) • S).toLinearMap (fun i => 4 * mu i) hS4 hl4 0
  simp only [ContinuousLinearMap.coe_coe, inner_zero_left, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Real.exp_zero, mul_one] at key
  beta_reduce at key
  have hint : ∀ y : RvsV m, (rexp (-rvsM S - rvsQuad S y)) ^ 4
      = (∏ i, (1 + mu i) ^ (1 / 2 : ℝ)) ^ 4 * rexp (-(1 / 2) * ⟪y, ((4:ℝ) • S) y⟫) := by
    intro y
    rw [rvs_integrand_eq S b mu hS hpos y, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    have e4 : ((4:ℝ) • S) y = (4:ℝ) • S y := by simp
    rw [e4, real_inner_smul_right]
    push_cast
    ring
  simp_rw [hint]
  rw [integral_const_mul, key, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (hpos i), Real.rpow_def_of_pos (hpos4 i), ← Real.exp_natCast_mul,
    ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Fourth moment bound in an orthonormal eigenbasis with `|μᵢ| ≤ 1/7`. -/
lemma rvs_fourth_eig_le {m : ℕ} (S : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (mu : Fin m → ℝ)
    (hS : ∀ i, S (b i) = mu i • b i) (hmu : ∀ i, |mu i| ≤ 1 / 7) :
    ∫ y, (rexp (-rvsM S - rvsQuad S y)) ^ 4 ∂(stdGaussian (RvsV m)) ≤ rexp (25 * rvsHS S) := by
  rw [rvs_fourth_eig S b mu hS hmu, rvs_HS_eq S b mu hS, Finset.mul_sum, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ => ?_)
  exact rvs_a_bound (mu i) (hmu i)

/-- Fourth moment bound for a symmetric `h` with `‖h‖ ≤ 1/8` (absolute constant 25). -/
theorem rvs_gauss_four {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) :
    ∫ y, (rexp (-rvsM h - rvsQuad h y)) ^ 4 ∂(stdGaussian (RvsV m)) ≤ rexp (25 * rvsHS h) := by
  have hn : Module.finrank ℝ (RvsV m) = m := finrank_euclideanSpace_fin
  have hb : ∀ i, h (hh.eigenvectorBasis hn i) = (hh.eigenvalues hn i) • hh.eigenvectorBasis hn i :=
    fun i => hh.apply_eigenvectorBasis hn i
  have hlam : ∀ i, |hh.eigenvalues hn i| ≤ 1 / 8 := by
    intro i
    have := hop (hh.eigenvectorBasis hn i)
    rw [hb i, norm_smul, (hh.eigenvectorBasis hn).norm_eq_one i, mul_one, Real.norm_eq_abs] at this
    rw [mul_one] at this
    exact this
  exact rvs_fourth_eig_le h (hh.eigenvectorBasis hn) (hh.eigenvalues hn) hb
    (fun i => by linarith [hlam i, abs_nonneg (hh.eigenvalues hn i)])

end RieszChaos.ProofsB
