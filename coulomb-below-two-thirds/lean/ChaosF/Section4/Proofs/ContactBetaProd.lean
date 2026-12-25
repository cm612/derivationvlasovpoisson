module
public import ChaosF.Section4.Proofs.ContactBeta1
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff

theorem cbBeta_iterated (n : ℕ) (hn : n ≤ 3) (x : ℝ) :
    ‖iteratedFDeriv ℝ n cbBeta x‖ ≤ 2^n * cbBeta x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  interval_cases n
  · simp [abs_of_pos (cbBeta_positive x)]
  · simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact (cbBeta_first_bound x).trans (by norm_num; linarith [cbBeta_positive x])
  · simp only [show (2:ℕ)=1+1 by omega,iteratedDeriv_succ,iteratedDeriv_zero]
    exact (cbBeta_second_bound x).trans (by norm_num; linarith [cbBeta_positive x])
  · simp only [show (3:ℕ)=2+1 by omega,show (2:ℕ)=1+1 by omega,iteratedDeriv_succ,iteratedDeriv_zero]
    exact (cbBeta_third_bound x).trans (by norm_num; linarith [cbBeta_positive x])

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine pullback of one positive exponential factor. -/
theorem cbBeta_affine (L : E →L[ℝ] ℝ) (a : ℝ) (n : ℕ) (hn : n≤3) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => cbBeta (a+L y)) x‖ ≤
      (2*‖L‖)^n * cbBeta (a+L x) := by
  let f : ℝ → ℝ := fun y => cbBeta (a+y)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := cbBeta_smooth.comp (contDiff_const.add contDiff_id)
  have he : (fun y : E => cbBeta (a+L y)) = f ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right hf x (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ by exact le_top))]
  have he' : iteratedFDeriv ℝ n f (L x) = iteratedFDeriv ℝ n cbBeta (a+L x) :=
    iteratedFDeriv_comp_add_left n a (L x)
  rw [he']
  calc
    _ ≤ ‖iteratedFDeriv ℝ n cbBeta (a+L x)‖ * ∏ _i : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ n cbBeta (a+L x)‖ * ‖L‖^n := by simp
    _ ≤ (2^n * cbBeta (a+L x))*‖L‖^n := mul_le_mul_of_nonneg_right (cbBeta_iterated n hn _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Relative derivative bounds are stable under products, with the sum
of the two derivative length scales. -/
theorem cb_relative_mul (f g : E → ℝ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf0 : ∀ x, 0≤f x) (hg0 : ∀ x,0≤g x)
    (hf' : ∀ n≤3, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ A^n * f x)
    (hg' : ∀ n≤3, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ B^n * g x)
    (n : ℕ) (hn : n≤3) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => f y*g y) x‖ ≤ (A+B)^n*(f x*g x) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*‖iteratedFDeriv ℝ i f x‖*
      ‖iteratedFDeriv ℝ (n-i) g x‖ :=
      norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ by exact le_top))
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(A^i*f x)*(B^(n-i)*g x) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hf' i (hi'.trans hn) x) (by positivity))
        (hg' (n-i) ((Nat.sub_le _ _).trans hn) x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hA _) (hf0 x)))
    _ = ∑ i ∈ Finset.range (n+1), (A^i*B^(n-i)*(n.choose i : ℝ))*(f x*g x) := by
      apply Finset.sum_congr rfl
      intro i hi; ring
    _ = _ := by rw [← Finset.sum_mul,← add_pow]
/-- Relative derivative estimates with a common constant pass to finite sums,
without a factor counting the number of summands. -/
theorem cb_relative_sum {ι : Type*} (S : Finset ι) (F : ι → E → ℝ) (A : ℝ)
    (hF : ∀ j ∈ S, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hF' : ∀ j ∈ S, ∀ n ≤ 3, ∀ x, ‖iteratedFDeriv ℝ n (F j) x‖ ≤ A^n * F j x)
    (n : ℕ) (hn : n≤3) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ j ∈ S, F j y) x‖ ≤ A^n * ∑ j ∈ S, F j x := by
  rw [iteratedFDeriv_sum (fun j hj => (hF j hj).of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ by exact le_top)))]
  simp only [Finset.sum_apply]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hF' j hj n hn x).trans_eq (Finset.mul_sum _ _ _).symm)

end
end ChaosF.Proofs
