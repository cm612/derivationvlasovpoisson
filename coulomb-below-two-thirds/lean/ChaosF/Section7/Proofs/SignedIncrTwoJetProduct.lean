module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open scoped ContDiff

/-- The first and second derivative product bounds with separate
value and derivative budgets. -/
theorem signed_incr_twojet_product {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : X)
    (F₀ F₁ F₂ G₀ G₁ G₂ : ℝ)
    (hF₀ : ‖f x‖ ≤ F₀) (hF₁ : ‖iteratedFDeriv ℝ 1 f x‖ ≤ F₁)
    (hF₂ : ‖iteratedFDeriv ℝ 2 f x‖ ≤ F₂)
    (hG₀ : ‖g x‖ ≤ G₀) (hG₁ : ‖iteratedFDeriv ℝ 1 g x‖ ≤ G₁)
    (hG₂ : ‖iteratedFDeriv ℝ 2 g x‖ ≤ G₂) :
    ‖iteratedFDeriv ℝ 1 (fun y => f y*g y) x‖ ≤ F₀*G₁+F₁*G₀ ∧
    ‖iteratedFDeriv ℝ 2 (fun y => f y*g y) x‖ ≤ F₀*G₂+2*F₁*G₁+F₂*G₀ := by
  have h (j : ℕ) (hj : j≤2) :=
    norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hj : (j : ℕ∞ω)≤2)
  have hF₀' : 0≤F₀ := (norm_nonneg _).trans hF₀
  have hF₁' : 0≤F₁ := (norm_nonneg _).trans hF₁
  have hF₂' : 0≤F₂ := (norm_nonneg _).trans hF₂
  rw [norm_iteratedFDeriv_one] at hF₁ hG₁
  have h_f : |f x| ≤ F₀ := by simpa only [Real.norm_eq_abs] using hF₀
  constructor
  · refine (h 1 (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ]
    rw [show (1-0:ℕ)=1 by decide,show (1-1:ℕ)=0 by decide,
      norm_iteratedFDeriv_one,norm_iteratedFDeriv_zero]
    exact add_le_add (mul_le_mul h_f hG₁ (norm_nonneg _) hF₀')
      (mul_le_mul hF₁ hG₀ (norm_nonneg _) hF₁')
  · refine (h 2 (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ]
    rw [show (2-0:ℕ)=2 by decide,show (2-1:ℕ)=1 by decide,show (2-2:ℕ)=0 by decide,
      norm_iteratedFDeriv_one,norm_iteratedFDeriv_zero]
    have h₁ := mul_le_mul hF₁ hG₁ (norm_nonneg _) hF₁'
    have h₀ := mul_le_mul h_f hG₂ (norm_nonneg _) hF₀'
    have h₂ := mul_le_mul hF₂ hG₀ (norm_nonneg _) hF₂'
    simpa only [mul_assoc] using (add_le_add (add_le_add h₀
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤2))) h₂)

end ChaosF.S7
