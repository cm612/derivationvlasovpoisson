module

public import RieszChaos.ProofsB.SoftReverse.RvsGauCplxN

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Remainder in `rvsCF z = exp(z²/4 + rvsR z)`. -/
noncomputable def rvsR (z : ℂ) : ℂ := -z / 2 + Complex.log (1 - z) * (-(1 / 2 : ℂ)) - z ^ 2 / 4

lemma rvs_cf_eq (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : rvsCF z = cexp (z ^ 2 / 4 + rvsR z) := by
  have h1 : (1 : ℂ) - z ≠ 0 := by
    intro h0
    have : z = 1 := by linear_combination -h0
    rw [this] at hz
    norm_num at hz
  unfold rvsCF rvsR
  rw [Complex.cpow_def_of_ne_zero h1, ← Complex.exp_add]
  congr 1
  ring

lemma rvs_R_bound (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ‖rvsR z‖ ≤ ‖z‖ ^ 3 / 3 := by
  have hw : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hw
  have hLT : Complex.logTaylor (2 + 1) (-z) = -z - z ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [hLT, norm_neg] at h
  have hpos : (0 : ℝ) < 1 - ‖z‖ := by linarith
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  have hR : rvsR z = -(1 / 2 : ℂ) * (Complex.log (1 + -z) - (-z - z ^ 2 / 2)) := by
    unfold rvsR
    rw [sub_eq_add_neg]
    ring
  rw [hR, norm_mul]
  have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_neg]
    simp
  rw [hhalf]
  have hz3 : 0 ≤ ‖z‖ ^ 3 := by positivity
  have key : ‖Complex.log (1 + -z) - (-z - z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 * 2 / 3 := by
    have h2 : ‖z‖ ^ (2 + 1) * (1 - ‖z‖)⁻¹ / ((2 : ℕ) + 1 : ℝ) ≤ ‖z‖ ^ 3 * 2 / 3 := by
      have hz0 : 0 ≤ ‖z‖ ^ (2 + 1) := by positivity
      rw [show ‖z‖ ^ (2 + 1) = ‖z‖ ^ 3 by norm_num]
      have : ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 3 * 2 := mul_le_mul_of_nonneg_left hinv hz3
      norm_num at this ⊢
      linarith
    linarith
  linarith

/-- Approximation of the characteristic function of `rvsQuad h` by a Gaussian-type exponential,
with an explicit remainder. -/
lemma rvs_charFun_approx {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (t : ℝ) (ht : ∀ i, |t * lam i| ≤ 1 / 2) :
    ∃ R : ℂ, charFun ((stdGaussian (RvsV m)).map (rvsQuad h)) t
        = cexp (((-(t ^ 2 / 4) * ∑ i, lam i ^ 2 : ℝ) : ℂ) + R)
      ∧ ‖R‖ ≤ |t| ^ 3 / 3 * ∑ i, |lam i| ^ 3 := by
  have hz : ∀ i, ‖((t * lam i : ℝ) : ℂ) * I‖ ≤ 1 / 2 := by
    intro i
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact ht i
  refine ⟨∑ i, rvsR (((t * lam i : ℝ) : ℂ) * I), ?_, ?_⟩
  · rw [rvs_charFun_quad h b lam hb t]
    simp_rw [rvs_cf_eq _ (hz _)]
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.sum_add_distrib]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (((t : ℂ) * (lam i : ℂ)) ^ 2 / 4) * Complex.I_sq
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (rvs_R_bound _ (hz i)).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, mul_pow]
    ring

end RieszChaos.ProofsB
