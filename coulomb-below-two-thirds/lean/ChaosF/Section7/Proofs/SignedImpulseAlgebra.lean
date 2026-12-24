module
public import ChaosF.Section7.Proofs.SignedCoverBudgets
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace ChaosF.S7
open S6

/-- Do not replace an interaction row by its pointwise supremum before
squaring the weighted impulse. Expansion retains both source slots
and keeps the diagonal contribution available for its sharper bound. -/
theorem signed_weighted_square_expansion {ι : Type*} (S : Finset ι) (H v : ι → ℝ)
    (a : ℝ) (hH : ∀ k∈S, 0 ≤ H k) :
    (∑ k∈S, H k*(a+v k))^2  ≤ 
      ∑ k∈S, ∑ l∈S, H k*H l*(2*a^2+v k^2+v l^2) := by
  rw [pow_two,Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro l hl
  have h : (a+v k)*(a+v l) ≤ 2*a^2+v k^2+v l^2 := by
    nlinarith [sq_nonneg (a-v k),sq_nonneg (a-v l),sq_nonneg (v k-v l)]
  calc
    _ = (H k*H l)*((a+v k)*(a+v l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg (hH k hk) (hH l hl))

/-- Separate coincident-source from distinct-source terms, so that the
diagonal can use a true second moment rather than two first moments. -/
theorem signed_double_source_split {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ι → ℝ) :
    (∑ k∈S, ∑ l∈S, f k l) =
      (∑ k∈S, f k k)+(∑ k∈S, ∑ l∈S.erase k, f k l) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [←Finset.sum_erase_add _ _ hk,add_comm]

/-- The clipped impulse gives an honest nonnegative mark. Its square
is not replaced by a pointwise bound in the tuple expansion. -/
theorem signed_dprime_squared_terms {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (i j : Fin N) :
    let S := (Finset.univ.erase i).erase j
    let a := fun k => ‖Jhat F L χ Zh k‖
    (dprime F L χ Zh i j)^2 ≤ scTau N^2 *
      ∑ k∈S, ∑ l∈S, Hw F L Zh i k*Hw F L Zh i l*(2*(a i)^2+(a k)^2+(a l)^2) := by
  let S := (Finset.univ.erase i).erase j
  let a := fun k => ‖Jhat F L χ Zh k‖
  change (scTau N*(∑ k∈S, Hw F L Zh i k*(a i+a k)))^2 ≤ _
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (signed_weighted_square_expansion S (Hw F L Zh i) a (a i) ?_)
    (sq_nonneg _)
  intro k hk
  apply le_min zero_le_one
  unfold Pred.Bw
  apply mul_nonneg (by unfold charge scTau powScale; positivity)
  apply MeasureTheory.integral_nonneg
  intro u
  unfold scRf powScale
  positivity

end ChaosF.S7
