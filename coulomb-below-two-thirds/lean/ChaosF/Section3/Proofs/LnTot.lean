/-
# The integrated bound of the line action, as a statement

`LineTotal` is the interface between the integration in time (`LnE3`) and the three conclusions (`LnF`).
-/
module

public import ChaosF.Section3.Proofs.LnSD
public import ChaosF.Section3.Proofs.SparseCell

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

/-- The time integral of the kinetic, pair and triple sums, in the setting of `LineAction`. -/
def LineTotal (ζ : ℝ → ℝ) (ν C₀ : ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ε H V a t₁ t₂ n : ℝ,
      (∀ x ∈ ({ε, H, V, n} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (m : ℝ)) → H ≤ 1 →
      a ≤ t₁ → t₁ < t₂ → t₂ ≤ a + 3 * H → charge N / ε * n / V ^ 2 ≤ (N : ℝ) ^ (-ν) →
      ∀ (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), IsSystem ζ ε A t₁ t₂ γ f →
        (∀ i ∈ A, ∀ t ∈ Icc t₁ t₂, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ)) →
        (∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) ^ (m : ℝ) →
        ∀ c : Phase, (∀ t ∈ Ico t₁ t₂, ((near A H a t (bigRadius N V) c (γ t)).card : ℝ) ≤ C₀ * logScale N ^ m * n) →
          (∫ t in t₁..t₂, (la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
              + la_PrS ζ (charge N) ε H V a c t (γ t) A)) ≤
            C * logScale N ^ m' * V * budget 1 ζ ε A H a V c γ f t₁ t₂ ^ 2

end ChaosF.Proofs
