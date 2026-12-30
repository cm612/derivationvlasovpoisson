module

public import RieszChaos.ProofsB.SoftReverse.RvsTruncOne
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Scaled truncation `g_A x = A · g₁(x − log A)`. -/
noncomputable def rvsTruncGA (A x : ℝ) : ℝ := A * rvsTruncG1 (x - Real.log A)

lemma rvsTruncGA_deriv (A : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (rvsTruncGA A) x = A * iteratedDeriv k rvsTruncG1 (x - Real.log A) := by
  have hg : rvsTruncGA A = fun z => A * (fun y => rvsTruncG1 (y - Real.log A)) z := rfl
  rw [hg, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const]

lemma rvsTruncGA_identity {A : ℝ} (hA : 0 < A) (x : ℝ) :
    A * Real.exp (x - Real.log A) = Real.exp x := by
  rw [Real.exp_sub, Real.exp_log hA]
  field_simp

lemma rvsTruncGA_eq_exp {A : ℝ} (hA : 1 ≤ A) {x : ℝ} (hx : Real.exp x ≤ A) :
    rvsTruncGA A x = Real.exp x := by
  have hA0 : 0 < A := by linarith
  have hxl : x ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos x) hx
    rwa [Real.log_exp] at this
  unfold rvsTruncGA
  rw [rvsTruncG1_eq_exp (by linarith), rvsTruncGA_identity hA0 x]

lemma rvsTruncGA_nonneg {A : ℝ} (hA : 1 ≤ A) (x : ℝ) : 0 ≤ rvsTruncGA A x :=
  mul_nonneg (by linarith) (rvsTruncG1_nonneg _)

lemma rvsTruncGA_le_two {A : ℝ} (hA : 1 ≤ A) (x : ℝ) : rvsTruncGA A x ≤ 2 * A := by
  unfold rvsTruncGA
  nlinarith [rvsTruncG1_le_two (x - Real.log A)]

lemma rvsTruncGA_le_exp {A : ℝ} (hA : 1 ≤ A) (x : ℝ) : rvsTruncGA A x ≤ Real.exp x := by
  have hA0 : 0 < A := by linarith
  unfold rvsTruncGA
  calc A * rvsTruncG1 (x - Real.log A) ≤ A * Real.exp (x - Real.log A) :=
        mul_le_mul_of_nonneg_left (rvsTruncG1_le_exp _) hA0.le
    _ = Real.exp x := rvsTruncGA_identity hA0 x

lemma rvsTruncGA_monotone {A : ℝ} (hA : 1 ≤ A) : Monotone (rvsTruncGA A) := by
  intro x y hxy
  unfold rvsTruncGA
  exact mul_le_mul_of_nonneg_left (rvsTruncG1_mono (sub_le_sub_right hxy _)) (by linarith)

lemma rvsTruncGA_contDiff (A : ℝ) : ContDiff ℝ ∞ (rvsTruncGA A) :=
  contDiff_const.mul (rvsTruncG1_contDiff.comp (contDiff_id.sub contDiff_const))

lemma rvsTruncGA_remainder {A : ℝ} (hA : 1 ≤ A) (x : ℝ) :
    0 ≤ Real.exp x - rvsTruncGA A x ∧ Real.exp x - rvsTruncGA A x ≤ A⁻¹ * Real.exp (2 * x) := by
  have hA0 : 0 < A := by linarith
  have hle := rvsTruncGA_le_exp hA x
  have hge := rvsTruncGA_nonneg hA x
  refine ⟨by linarith, ?_⟩
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  rw [h2]
  by_cases hc : Real.exp x ≤ A
  · rw [rvsTruncGA_eq_exp hA hc, sub_self]
    exact mul_nonneg (inv_nonneg.2 hA0.le) (mul_nonneg (Real.exp_pos x).le (Real.exp_pos x).le)
  · push_neg at hc
    have hrhs : A⁻¹ * (Real.exp x * Real.exp x) = Real.exp x * (Real.exp x / A) := by
      field_simp
    rw [hrhs]
    have h1 : 1 ≤ Real.exp x / A := (one_le_div hA0).2 hc.le
    have := le_mul_of_one_le_right (Real.exp_pos x).le h1
    linarith

/-- Spectrum of `g_A` for `A ≥ 1` (`T2`): smooth, monotone, equal to `exp` below `A`,
`0 ≤ g_A ≤ min(exp, 2A)`, and `0 ≤ exp − g_A ≤ A⁻¹ exp(2x)`. -/
theorem rvsTruncScale_spec {A : ℝ} (hA : 1 ≤ A) :
    ContDiff ℝ ∞ (rvsTruncGA A) ∧ Monotone (rvsTruncGA A) ∧
    (∀ x, Real.exp x ≤ A → rvsTruncGA A x = Real.exp x) ∧
    (∀ x, 0 ≤ rvsTruncGA A x ∧ rvsTruncGA A x ≤ min (Real.exp x) (2 * A)) ∧
    (∀ x, 0 ≤ Real.exp x - rvsTruncGA A x ∧
      Real.exp x - rvsTruncGA A x ≤ A⁻¹ * Real.exp (2 * x)) :=
  ⟨rvsTruncGA_contDiff A, rvsTruncGA_monotone hA, fun x hx => rvsTruncGA_eq_exp hA hx,
    fun x => ⟨rvsTruncGA_nonneg hA x, le_min (rvsTruncGA_le_exp hA x) (rvsTruncGA_le_two hA x)⟩,
    fun x => rvsTruncGA_remainder hA x⟩

/-- Uniform derivative bound for `g_A` (`T2`): `|∂^k g_A| ≤ C A` for `k ≤ 3`, `A ≥ 1`,
with an absolute constant `C`. -/
theorem rvsTruncScale_deriv :
    ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ k ≤ 3, ∀ x, |iteratedDeriv k (rvsTruncGA A) x| ≤ C * A := by
  obtain ⟨C, hC⟩ := rvsTruncOne_spec.2.2.2.2.2.2.2
  refine ⟨C, fun A hA k hk x => ?_⟩
  have hA0 : 0 ≤ A := by linarith
  rw [rvsTruncGA_deriv, abs_mul, abs_of_nonneg hA0, mul_comm C A]
  exact mul_le_mul_of_nonneg_left (hC k hk _) hA0

end RieszChaos.ProofsB
