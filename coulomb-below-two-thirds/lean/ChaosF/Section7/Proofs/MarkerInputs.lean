module

public import ChaosF.Section7.SignedDefs

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

abbrev MarkerMeanInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
          |∫ x, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw s Zh M e)| ≤ C' * logScale N ^ m' * (jStar N * (gz 16 N * (scRho N / scRf N) ^ 8 + scRf N / scBf N + h' ^ 2))

abbrev MarkerSecondInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (e : Fin n) (ω : Fin n → Pos × Pos),
          ∫ x, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) ≤ C' * logScale N ^ m' * (α ^ 2 * (charge N ^ 2 / scRf N ^ 2)) ∧
          ∀ C₁ : Finset (Fin n), |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ ω e| ≤ C' * logScale N ^ m' * (α * sStar2 F.E N)

abbrev MarkerRestoreInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ ξ : Fin N → Pos, let X := Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ; let w' := fun e d => C' * logScale N ^ m' * (jStar N * (scRf N / scRho N) * bpair F s Zh M e d)
          (∀ C₁ C₂ : Finset (Fin n), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
            ∫ x, |X C₁ (Function.update ω e x) e - X C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤ ∑ d ∈ C₂.erase e, w' e d) ∧
          ∀ (κ : Fin n → ℕ) (S₁ : Finset (Fin n)), ∫ ω, ∏ e ∈ S₁, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw s Zh M)) ≤
            ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w' e d

end ChaosF.S7
