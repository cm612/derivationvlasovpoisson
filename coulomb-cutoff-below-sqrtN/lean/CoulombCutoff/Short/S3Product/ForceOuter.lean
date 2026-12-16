module

public import CoulombCutoff.Short.S3Product.Exponents
public import CoulombCutoff.Infra.Probability.Bernstein

/-!
# The force error, outer part: `eq:force` (3.3b), `|x_i - x_k| > b`

Realises the outer part of the second estimate of `eq:force` (rev4 L476-485, R4.3.6, node A.S3.4):
split `∑_{k∈I} C_ik` at `b = N^{-1/4}`; "retain the field subtraction in the outer part"; Bernstein
bounds each partial row in absolute value by `C_A (b + √(p/(Nb)) + p/(N b²)) ≲_A b`, since the
omitted field is `O(b)` and the outer force has second moment `O(1/b)`.
Lean form: `outerRow` is the vector `∑_{k ∈ I, k ≠ i} [N⁻¹ K_ε(x_i - x_k) 1_{|x_i-x_k|>b} - (N-1)⁻¹ E_t(x_i)]`;
the exceptional set (over a fixed `I`) has probability `≤ e^{-Ap}` for all rows at once.
Proof route: the summands are centred, bounded signed vector variables, so the variance form
`bernstein_signed_vector` (Infra/Probability/Bernstein.lean, `bernstein_signed` coordinatewise;
REVIEW_FINDINGS F9) applies, not `bernstein_sum_le` (non-negative variables).

Main declarations: `outerRow`, `force_outer_part_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The outer part of the row sum over `I` at distance threshold `b`, keeping the field
subtraction (rev4 L478; A.S3.4). -/
noncomputable def outerRow (ω : ℝ) (f : ℝ → Phase → ℝ) (t b : ℝ) {N : ℕ} (I : Finset (Fin N))
    (Z : Config N) (i : Fin N) : Pos :=
  ∑ k ∈ I.erase i,
    ((if b < ‖(Z i).1 - (Z k).1‖ then
        (N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1) else 0)
      - ((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1)

/-- **`eq:force` (3.3b), outer part (R4.3.6; A.S3.4).** For a prescribed `I`, with parameter `A`,
all outer rows (`b = N^{-1/4}`) are `≤ C_A b`. -/
theorem force_outer_part_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C → ∀ I : Finset (Fin N),
        ParamExceptional A N (sliceMeasure f t)
          {Z | ∃ i : Fin N, C_A * outerScale N <
            ‖outerRow ω f t (outerScale N) I Z i‖} := by
  sorry

end CoulombCutoff
