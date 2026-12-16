module

public import CoulombCutoff.Short.S3Product.OmitSum
public import CoulombCutoff.Short.S3Product.OmitRows

/-!
# Lemma 4 (`lem:omit`): omitting a few labels

Realises Lemma 4 of rev4 (`lem:omit`, printed number 4, L430-461; node A.S3.8; Q8, D8): for
symmetric `H` with `N sup_z ∫ H(z,z') dμ(z') ≲ 1` and `D₀ = N^{1/200}`, with parameter `A` one can
retain a set `𝒢` of all but `O(p)` labels such that, omitting the diagonal,
`max_i ∑_{j∈𝒢} H_ij ≤ D₀` and `max_{i∈𝒢} ∑_j H_ij ≤ D₀`.
Lean form (reading D8 of PLAN §7.2): `0 ≤ H ≤ 2` (the application in §4.2 has `H ≤ 2`); the
hypothesis "`≲ 1`" is `N sup_z ∫ H ≤ C₁ (log N)^{C₁}` (the paper's `≲` convention of §3
allows a power of `log N`, cf. R4.4.7); `𝒢 = omitGood H D₀ Z` is an explicit function of
the configuration (first in a fixed order; A.S3.9), so no choice is involved; the `O(p)` is an
explicit `C p` with `C` depending only on `C₁`. Constants: `∀ C₁, ∃ C, ∀ A ≥ 1, ∃ N₀`, uniform in
`μ` and `H`. The exceptional set is the set where the three conclusions fail.
Differs from the paper: (a) one statement for a single `H`; the paper's application to the pair
`(H, Γ)` (eq:good, R4.4.12) is by applying this twice and intersecting the two retained sets
(`O(2p)` omitted, two exceptional sets); (b) "used only once" is not reflected.

Main declarations: `OmitStatement`, `omit_labels_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Lemma 4 (`lem:omit`; A.S3.8; D8).** -/
def OmitStatement : Prop :=
  ∀ C₁ : ℝ, ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase),
    IsProbabilityMeasure μ → ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
    (∀ z z', H z z' = H z' z) → (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) →
    (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ C₁ * Real.log N ^ C₁) →
      ParamExceptional A N μ
        {Z | ¬ ((((omitGood H (D0Scale N) Z)ᶜ.card : ℕ) : ℝ) ≤ C * pScale N ∧
          (∀ i, ∑ j ∈ (omitGood H (D0Scale N) Z).erase i, H (Z i) (Z j) ≤ D0Scale N) ∧
          (∀ i ∈ omitGood H (D0Scale N) Z,
            ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ D0Scale N))}

/-- Lemma 4 holds (A.S3.8): from A.S3.9-A.S3.13. -/
theorem omit_labels_holds : OmitStatement := by
  sorry

end CoulombCutoff
