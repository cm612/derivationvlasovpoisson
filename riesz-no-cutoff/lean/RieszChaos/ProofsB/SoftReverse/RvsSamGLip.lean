module

public import RieszChaos.ProofsB.SoftReverse.RvsTruncProd

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Lipschitz bound for `g_A` with the uniform derivative constant. -/
lemma rvsTruncGA_lip (C : ℝ) (hC : ∀ A : ℝ, 1 ≤ A → ∀ k ≤ 3, ∀ x,
      |iteratedDeriv k (rvsTruncGA A) x| ≤ C * A) {A : ℝ} (hA : 1 ≤ A) (u v : ℝ) :
    |rvsTruncGA A u - rvsTruncGA A v| ≤ |C| * A * |u - v| := by
  have hd : ∀ x, ‖deriv (rvsTruncGA A) x‖ ≤ |C| * A := by
    intro x
    rw [← iteratedDeriv_one, Real.norm_eq_abs]
    exact (hC A hA 1 (by norm_num) x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by linarith))
  have hdiff : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ (rvsTruncGA A) x := fun x _ =>
    ((rvsTruncGA_contDiff A).differentiable (by simp)).differentiableAt
  have := Convex.norm_image_sub_le_of_norm_deriv_le hdiff (fun x _ => hd x) convex_univ
    (mem_univ v) (mem_univ u)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this

/-- Lipschitz bound for the product test function `φ y = g_A(c − σ y_r) g_A(c' − σ' y_{r'})`,
with an absolute constant. -/
lemma rvs_samg_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) (A : ℝ), 1 ≤ A →
    ∀ (c c' σ σ' : ℝ), |σ| ≤ 1 → |σ'| ≤ 1 → ∀ (r r' : Fin s) (y y' : Fin s → ℝ),
      |rvsTruncGA A (c - σ * y r) * rvsTruncGA A (c' - σ' * y r')
        - rvsTruncGA A (c - σ * y' r) * rvsTruncGA A (c' - σ' * y' r')|
        ≤ C * A ^ 2 * (|y r - y' r| + |y r' - y' r'|) := by
  obtain ⟨C, hC⟩ := rvsTruncScale_deriv
  refine ⟨2 * |C|, by positivity, fun s A hA c c' σ σ' hσ hσ' r r' y y' => ?_⟩
  have hA0 : 0 < A := by linarith
  have hb : ∀ u : ℝ, |rvsTruncGA A u| ≤ 2 * A := fun u => by
    rw [abs_of_nonneg (rvsTruncGA_nonneg hA u)]
    exact rvsTruncGA_le_two hA u
  have hlip := fun u v => rvsTruncGA_lip C hC hA u v
  set a := rvsTruncGA A (c - σ * y r)
  set a' := rvsTruncGA A (c - σ * y' r)
  set b := rvsTruncGA A (c' - σ' * y r')
  set b' := rvsTruncGA A (c' - σ' * y' r')
  have hA1 : |a - a'| ≤ |C| * A * |y r - y' r| := by
    refine (hlip _ _).trans ?_
    have : |c - σ * y r - (c - σ * y' r)| = |σ| * |y r - y' r| := by
      rw [show c - σ * y r - (c - σ * y' r) = -(σ * (y r - y' r)) by ring, abs_neg, abs_mul]
    rw [this]
    have h0 : 0 ≤ |C| * A := by positivity
    have h1 : |σ| * |y r - y' r| ≤ |y r - y' r| :=
      mul_le_of_le_one_left (abs_nonneg _) hσ
    nlinarith [abs_nonneg (y r - y' r)]
  have hB1 : |b - b'| ≤ |C| * A * |y r' - y' r'| := by
    refine (hlip _ _).trans ?_
    have : |c' - σ' * y r' - (c' - σ' * y' r')| = |σ'| * |y r' - y' r'| := by
      rw [show c' - σ' * y r' - (c' - σ' * y' r') = -(σ' * (y r' - y' r')) by ring, abs_neg,
        abs_mul]
    rw [this]
    have h1 : |σ'| * |y r' - y' r'| ≤ |y r' - y' r'| :=
      mul_le_of_le_one_left (abs_nonneg _) hσ'
    have h0 : 0 ≤ |C| * A := by positivity
    nlinarith [abs_nonneg (y r' - y' r')]
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hA2 : |a - a'| * |b| ≤ (|C| * A * |y r - y' r|) * (2 * A) :=
    mul_le_mul hA1 (hb _) (abs_nonneg _) (by positivity)
  have hB2 : |a'| * |b - b'| ≤ (2 * A) * (|C| * A * |y r' - y' r'|) :=
    mul_le_mul (hb _) hB1 (abs_nonneg _) (by positivity)
  nlinarith [hA2, hB2]

end RieszChaos.ProofsB
