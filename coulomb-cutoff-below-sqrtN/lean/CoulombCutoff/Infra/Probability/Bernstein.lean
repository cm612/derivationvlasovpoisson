module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import CoulombCutoff.Setting.PhaseSpace

/-!
# Bernstein's inequality for bounded nonnegative variables

Realises the Bernstein inequality used in rev4 §3.1 (R4.3.1, node A.I6.1): "a sum of independent
non-negative variables bounded by `b`, with total mean `u`, is `O_A(u + p b)` with parameter `A`".
Lean form: for independent `[0, b]`-valued `X i` with total mean `u`, the sum exceeds
`2 (u + t b)` with probability at most `e^{-t}` (from `E e^{X/b} ≤ exp((e-1) E X / b)` and
Chernoff, `e - 1 < 2`). The paper's parameter-`A` form is the corollary with `t = A p`.
Differs from the paper: the implicit constant is the explicit `2`.

Signed form (REVIEW_FINDINGS F9): `bernstein_signed` is the variance form of Bernstein for centred
independent real variables with `|X_i| ≤ b` (rev4 eq:force outer part, where the summands
`N⁻¹ K_ε(x_i - x_k) 1_{|·|>b} - (N-1)⁻¹ E_t(x_i)` are centred and bounded but signed), with
`P(|∑ X_i| ≥ √(2σ² t) + (2/3) b t) ≤ 2 e^{-t}` (the classical constant is `b t/3` and one-sided;
this weaker two-sided form is stated). `bernstein_signed_vector` is the vector form for
`Pos`-valued variables via coordinates, losing a factor `√3` and a union bound over 3 coordinates.

Main declarations: `bernstein_sum_le`, `bernstein_sum_le_param`, `bernstein_signed`,
`bernstein_signed_vector`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

/-- Bernstein for independent `[0, b]`-valued variables (R4.3.1, A.I6.1):
`P(∑ Xᵢ ≥ 2 (∑ E Xᵢ + t b)) ≤ e^{-t}` for every `t ≥ 0`. -/
theorem bernstein_sum_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) b) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | 2 * (∑ i, ∫ ω', X i ω' ∂P + t * b) ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  sorry

/-- Parameter form of Bernstein (R4.3.1, A.I6.1): with `t = A p`, the sum is at most
`2 (u + A p b)` outside an event of probability `≤ e^{-A p}` ("`O_A(u + p b)` with parameter `A`"). -/
theorem bernstein_sum_le_param {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) b) (A p : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p) :
    P {ω | 2 * (∑ i, ∫ ω', X i ω' ∂P + A * p * b) ≤ ∑ i, X i ω} ≤
      ENNReal.ofReal (Real.exp (-(A * p))) :=
  bernstein_sum_le P X b hb hmeas hindep hbound (A * p) (mul_nonneg hA hp)

/-- **Bernstein, signed form** (REVIEW_FINDINGS F9; used by `force_outer_part_le`): for independent
real variables `X i`, centred, `|X i| ≤ b` a.s., with `∑ ∫ (X i)² ≤ σ²`,
`P(√(2σ² t) + (2/3) b t ≤ |∑ X i|) ≤ 2 e^{-t}` for every `t ≥ 0`. -/
theorem bernstein_signed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (b σsq : ℝ) (hb : 0 < b) (hσ : 0 ≤ σsq)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hcentred : ∀ i, ∫ ω', X i ω' ∂P = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b)
    (hvar : ∑ i, ∫ ω', (X i ω') ^ 2 ∂P ≤ σsq) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ |∑ i, X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  sorry

/-- **Bernstein, vector form** (REVIEW_FINDINGS F9), from `bernstein_signed` coordinatewise: for
independent `Pos`-valued `Y i` whose coordinates are centred with `|(Y i ω) j| ≤ b` a.s. and
`∑ ∫ ‖Y i‖² ≤ σ²`, `P(√3 (√(2σ² t) + (2/3) b t) ≤ ‖∑ Y i‖) ≤ 6 e^{-t}`. -/
theorem bernstein_signed_vector {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (Y : Fin n → Ω → Pos) (b σsq : ℝ) (hb : 0 < b)
    (hσ : 0 ≤ σsq) (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hcentred : ∀ i (j : Fin 3), ∫ ω', (Y i ω') j ∂P = 0)
    (hbound : ∀ i (j : Fin 3), ∀ᵐ ω ∂P, |(Y i ω) j| ≤ b)
    (hvar : ∑ i, ∫ ω', ‖Y i ω'‖ ^ 2 ∂P ≤ σsq) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | Real.sqrt 3 * (Real.sqrt (2 * σsq * t) + 2 / 3 * b * t) ≤ ‖∑ i, Y i ω‖} ≤
      ENNReal.ofReal (6 * Real.exp (-t)) := by
  sorry

end CoulombCutoff
