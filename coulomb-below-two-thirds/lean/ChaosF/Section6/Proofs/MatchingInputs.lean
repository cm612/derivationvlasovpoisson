module

public import ChaosF.Section6.PredDefs

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set
open scoped ENNReal

/-! Exact hypotheses supplied by the estimation nodes of Section 6. -/

abbrev MatchingOffsetInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      IsProbabilityMeasure (F.hatLaw N s) ∧ (∀ z, IsProbabilityMeasure (F.offLaw N s z)) ∧ (∀ z, F.offLaw N s z {ξ | 1 < ‖ξ‖} = 0) ∧
      ∀ z, 0 < F.hatDens N s z ∧ F.hatDens N s z ≤ C * Real.exp (-cf * ‖z.2‖) ∧ |F.hatDens N s z - F.E.f s z| ≤ C * scRf N * F.E.f s z ∧
        ∀ ξ, |F.offDens N s z ξ - P.ψ ξ| ≤ C * scRf N * P.ψ ξ

abbrev MatchingCapInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N), IsMatching M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n), e ∈ C₁ → (∀ ω, |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω e| ≤ C * sStar2 F.E N) ∧
        ∀ ω ω' : Fin n → Pos × Pos, ω e = ω' e → (∀ d, d ∉ C₁ → ω d = ω' d) → F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω e = F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω' e

abbrev MatchingPriceInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M →
        ∑ e, ∑ d ∈ Finset.univ.erase e, F.price s A Zh M e d ≤ C' * logScale N ^ m * (scRf N / scRho N) * (N * scTau N * scRho N * (scTau N ^ 2 * ff N) + likelihoodScale N * jStar N)

abbrev MatchingMeasurableInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) : Prop :=
    ∀ (F : Pred) (N : ℕ) (s : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₁ ≤ t₂) (h₃ : t₂ ≤ F.θ),
    (∀ i j : Fin N, Measurable fun Z : Config N => F.mult s Z i j * F.work s Z (Icc t₁ t₂) i j) ∧
    ∀ (Zh : Config N) (ξ : Fin N → Pos) (n : ℕ) (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n), Measurable fun ω => F.Xval s Zh (Icc t₁ t₂) M ξ C ω e

abbrev MatchingMeanInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
        |∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw s Zh M e)| ≤ C' * F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2 * ((scRho N / scRf N) ^ 8 + scRf N / scBf N)

abbrev MatchingSecondInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (e : Fin n) (ω : Fin n → Pos × Pos),
        ∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) ≤ C' * logScale N * (charge N / scRho N) * F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2

abbrev MatchingStepInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n)), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
        ∫ x, |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e - F.Xval s Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤
          ∑ d ∈ C₂.erase e, C' * logScale N * F.price s A Zh M e d

abbrev MatchingProductInput (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (κ : Fin n → ℕ) (S₁ : Finset (Fin n)),
        ∫ ω, ∏ e ∈ S₁, |F.Xval s Zh (Icc t₁ t₂) M ξ {e} ω e - F.Xval s Zh (Icc t₁ t₂) M ξ (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw s Zh M)) ≤
          ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, C' * logScale N * F.price s A Zh M e d

end ChaosF.S6
