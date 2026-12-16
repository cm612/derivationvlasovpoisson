module

public import CoulombCutoff.Short.S3Product.Defs
public import CoulombCutoff.Infra.Probability.BernsteinRow

/-!
# The force error, row sums: `eq:force` (3.3a)

Realises the first estimate of `eq:force` (rev4 L473-476, R4.3.5, node A.S3.3):
`max_i ∑_k (|C_ik| + |C_ki|) ≲_A p M` with parameter `A`.
The paper's reason: Bernstein, "since the row means are bounded after summation" (each term of
the row is `≤ M` since `|K_ε| ≤ ε⁻²`; the means sum to `O(1)` by `‖ρ_t‖_∞, ‖E_t‖_∞ ≲ 1`).
Lean form: `∀ A ≥ 1, ∃ N₀ C_A`, for all `N ≥ N₀`, all `f, t` satisfying `SlicedBounds` with the
fixed constants `c', C` (so `N₀, C_A` are uniform in `f, t`); the exceptional set is
`{Z | ∃ i, C_A p M < ∑_k (|C_ik| + |C_ki|)}` under `(f_t dz)^{⊗N}`; `≲_A` is a plain constant.
The paper's "max over `i`" costs a union bound over `N` labels, absorbed by taking `A` larger
(Q16: stated for `A` as in the paper, so `N₀` is chosen after enlarging `A` internally).

Main declarations: `force_row_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:force` (3.3a) (R4.3.5; A.S3.3; Q16).** -/
theorem force_row_bound (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C →
        ParamExceptional A N (sliceMeasure f t)
          {Z | ∃ i : Fin N, C_A * pScale N * Mscale N <
            ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖)} := by
  sorry

end CoulombCutoff
