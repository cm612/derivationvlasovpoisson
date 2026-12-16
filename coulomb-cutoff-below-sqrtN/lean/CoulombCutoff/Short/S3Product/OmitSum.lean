module

public import CoulombCutoff.Short.S3Product.OmitUnion
public import CoulombCutoff.Short.S3Product.OmitBase

/-!
# Lemma 4, step (4): summation over lengths and levels

Realises step (4) of the proof of Lemma 4 (rev4 L448-451; node A.S3.12; Q8: asserted): "since
`k_a ≥ √D₀`, summation over lengths and levels with `∑_a k_a ≥ p` costs at most `e^{-c p log N}`".
Lean form: the greedy removed set has at least `p` elements with probability at most
`e^{-c p log N}` (`c > 0` depends only on `C₁`), `N ≥ N₀(C₁)`. Used with `omitGreedy_spec`
(the removed set is a union of `l` disjoint groups with `∑ k_a = |R|`), `omit_union_bound`
(A.S3.10) and `omit_base_le` (A.S3.11): the sum over `(l, (m_a))` with `∑ k_a ≥ p` is
`≤ ∑ D₀^{-(1/6) ∑ k_a}` times the number `(count N)^l` of level choices, using `N^{C₀ l} ≤ D₀^{k_a/6 ·l}`.
Hence "`≥ p`" can be replaced by "`≥ A p`" for every `A`, and the failure probability is `≤ e^{-Ap}`
for `N ≥ N₀(A)`: `omit_failure_prob_le_param`.

Main declarations: `omit_failure_prob_le`, `omit_failure_prob_le_param`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Step (4) (A.S3.12; Q8).** -/
theorem omit_failure_prob_le (C₁ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase), IsProbabilityMeasure μ →
      ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Λ : ℝ, 1 ≤ Λ → Λ ≤ C₁ * Real.log N ^ C₁ →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) →
        Measure.pi (fun _ : Fin N => μ)
          {Z | pScale N ≤ ((omitGreedy H (D0Scale N) Z).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c * pScale N * Real.log N))) := by
  sorry

/-- Parameter form of step (4) (A.S3.12): for every `A ≥ 1` there is `N₀` such that the greedy
rule removes fewer than `p` labels, with parameter `A`. -/
theorem omit_failure_prob_le_param (C₁ : ℝ) :
    ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase),
      IsProbabilityMeasure μ → ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Λ : ℝ, 1 ≤ Λ → Λ ≤ C₁ * Real.log N ^ C₁ →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) →
        ParamExceptional A N μ
          {Z | pScale N ≤ ((omitGreedy H (D0Scale N) Z).card : ℝ)} := by
  sorry

end CoulombCutoff
