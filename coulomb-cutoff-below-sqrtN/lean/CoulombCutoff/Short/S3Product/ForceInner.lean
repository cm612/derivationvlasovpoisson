module

public import CoulombCutoff.Short.S3Product.Exponents

/-!
# The force error, inner part: expectations

Realises the expectation estimates for the inner part of `eq:force` (3.3b) (rev4 L485-488, R4.3.6,
node A.S3.5): with `L_ik := N⁻¹ |K_ε(x_i - x_k)| 1_{|x_i - x_k| ≤ b}`, in
`∑_i (∑_k L_ik)²` the terms with distinct partners have total expectation `O(N b²)` and those with
the same partner `O(1/ε)`.
Lean form: expectations (Bochner integrals) under `(f_t dz)^{⊗N}` of the two sums over ordered
distinct labels, with a constant depending only on `c', C` (and `ω`); `N ≥ 3`.

Main declarations: `Lik`, `force_inner_expectation_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `L_ik := N⁻¹ |K_ε(x_i - x_k)| 1_{|x_i - x_k| ≤ b}` (rev4 L485; A.S3.5). -/
noncomputable def Lik (ω : ℝ) (b : ℝ) {N : ℕ} (Z : Config N) (i k : Fin N) : ℝ :=
  if ‖(Z i).1 - (Z k).1‖ ≤ b then
    (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ else 0

/-- **Inner expectations (R4.3.6; A.S3.5).** Distinct partners: `E ∑_{i,k≠k'} L_ik L_ik' ≲ N b²`;
same partner: `E ∑_{i,k} L_ik² ≲ ε⁻¹`; for `b = N^{-1/4}`. -/
theorem force_inner_expectation_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∃ C₁ : ℝ, ∀ N : ℕ, 3 ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C →
        (∫ Z, ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
            Lik ω (outerScale N) Z i k * Lik ω (outerScale N) Z i k'
          ∂productLaw f t N) ≤ C₁ * N * outerScale N ^ 2 ∧
        (∫ Z, ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
            Lik ω (outerScale N) Z i k ^ 2 ∂productLaw f t N) ≤
          C₁ * (shortCutoff N)⁻¹ := by
  sorry

end CoulombCutoff
