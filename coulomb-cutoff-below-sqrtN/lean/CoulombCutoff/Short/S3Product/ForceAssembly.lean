module

public import CoulombCutoff.Short.S3Product.Disjoint
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Short.S3Product.ForceOuter
public import CoulombCutoff.Short.S3Product.ForceInner

/-!
# The force error, assembly: `eq:force` (3.3b)

Realises the second estimate of `eq:force` (rev4 L476-492, R4.3.6, node A.S3.6; Q16, D11): for any
*fixed* prescribed `I`, with parameter `A`, `∑_i |∑_{k∈I} C_ik|² ≲_A ε⁻¹`.
Proof route (paper): split at `b = N^{-1/4}`; the outer part is `≲_A b` per row (A.S3.4), giving
`N b² ≲ ε⁻¹`; for the inner part expand `∑_i (∑_k L_ik)²`; the expectations are A.S3.5;
"in either sum the terms containing any one label cost `O_A((pM)²)`" (by `force_row_bound`
and symmetry), and since `p³ M² = o(ε⁻¹)` (A.S3.7) `eq:disjoint` (A.S3.1) applies to triples
and pairs separately with `n = ⌈A p⌉`.
Lean form: `force_inner_sq_sum_le` (inner part, the step using `eq:disjoint`) and
`force_sq_sum_le` (the statement of `eq:force` (3.3b)); the prescribed set `I` is fixed before the
points are drawn, as in Q16 (union over `I` is by colouring in A.S4.21, D11).
Differs from the paper: none beyond Q16 (the statement for a fixed `I`, not uniformly in `I`).

Main declarations: `force_inner_sq_sum_le`, `force_sq_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Inner part, with parameter `A` (R4.3.6; A.S3.6): `∑_i (∑_{k ∈ I} L_ik)² ≲_A ε⁻¹`. -/
theorem force_inner_sq_sum_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C → ∀ I : Finset (Fin N),
        ParamExceptional A N (sliceMeasure f t)
          {Z | C_A * (shortCutoff N)⁻¹ <
            ∑ i : Fin N, (∑ k ∈ I.erase i, Lik ω (outerScale N) Z i k) ^ 2} := by
  sorry

/-- **`eq:force` (3.3b) (R4.3.6; A.S3.6; Q16; D11).** For a fixed prescribed `I`, with parameter
`A`: `∑_i |∑_{k∈I} C_ik|² ≤ C_A ε⁻¹`. -/
theorem force_sq_sum_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C → ∀ I : Finset (Fin N),
        ParamExceptional A N (sliceMeasure f t)
          {Z | C_A * (shortCutoff N)⁻¹ <
            ∑ i : Fin N, ‖∑ k ∈ I, Cik ω f t Z i k‖ ^ 2} := by
  sorry

end CoulombCutoff
