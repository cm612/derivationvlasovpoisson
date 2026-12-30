module

public import RieszChaos.ProofsB.Lead.FinMain

/-!
# The first two leading terms of the exact-Coulomb flow: process limits

The definitions are in `ExactCoulombLeadingDefs`; the proof is in the folder `Lead`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

open RieszChaos

namespace RieszChaos.ProofsB

/-- **The leading process limits (`exactCoulomb_leading_limits`, TeX 3367–3369).**
This is the claim of the text omitted from the earlier B19 package: on the
unstopped interval `[0,T]`, the sum of the first two terms
`B_N(A_t^d)(Z(0)) + m(A_t^d)` of the exact-Coulomb decomposition satisfies
both process limits of Theorem 19, jointly, with the same Gaussian models
`SoftGaussianLimit (softBeta f) (softKappa f) T M` (independent Brownian
motions), under the exact initial law `G_0 = productLaw f 0 N`.

The exact-Coulomb flow `D.S`, the exact characteristics `D.Φ` and the exact
profile `f` are kept distinct from the superscript-`d` operators: the
latter use the regularised kernel `K^d` with the same profile `f` and frame
`Φ`, and enter only through `D.ops.Pkernel` and `A_t_R (D.ops.Ud N)`.

The horizon `T ∈ (0,T0]` is chosen from `σ`, `T0`, `χ` and the explicit
profile bounds `B` alone (before `f`, `fd`, `M`, the exact-Coulomb data `D`
and the Gaussian model `L`), in the chief's order
`∀ σ T0 χ B, ∃ T, ∀ f fd, SoftSetup … B → …`, with `T` still preceding
`∀ M, ∀ D, ∀ L`.  This node is NOT the full stopped identity
(`exactCoulomb_identity`) and asserts nothing about the first or second
integral. -/
theorem exactCoulomb_leading_limits :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 6 → 0 < T0 → SmoothCutoff χ →
        ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
          ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
            (h : SoftSetup σ T0 χ B f fd),
            ∀ (M : ℝ), 0 < M →
            ∀ (D : ExactCoulombSetup σ T0 χ f),
            ∀ (L : SoftGaussianLimit (softBeta f) (softKappa f) T M),
              ExactCoulombLeadingLimitConclusion h T M D L := by
  exact fin_leading_limits

end RieszChaos.ProofsB


