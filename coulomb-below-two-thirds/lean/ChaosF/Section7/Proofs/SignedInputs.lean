module

public import ChaosF.Section7.SignedDefs

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

/-- The outer data required by the signed increment estimates. -/
abbrev SignedOuter (P : Prof) (F : Pred) {N : ℕ} (L : Restart N) (Λ : ℝ) : Prop :=
  L.Ok F Λ ∧ L.Outer ∧ L.Em = outMark P N L.I.b ∧ L.T' = F.θ

abbrev SignedMatchingsInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ) : Prop :=
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → SignedOuter P F L (Cl * logScale N ^ ml) →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧ ∀ Zh ∈ G, ∃ S ⊆ F.canon L.I.a Zh A m₁, F.Coarse L.I.a Zh A (C * logScale N ^ m) S ∧
        ∃ K : ℕ, (K : ℝ) ≤ C * logScale N ^ m ∧ ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N), (∀ r, SignMatch F L χ A (C * logScale N ^ m) Zh S (M r)) ∧
          ∀ i ∈ S, ∀ j ∈ S, i < j → SufVisit F L A Zh i j → ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i)

abbrev SignedMeanInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → SignedOuter P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C * logScale N ^ m) Zh S M → ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos, let Λ := C' * logScale N ^ m'; let D₀ := dpair F L χ Zh M e
        ∫ x, |Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e| ∂(F.pairLaw L.I.a Zh M e) ≤ Λ * (charge N / scRf N ^ 2 * D₀) ∧
        |∫ x, Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw L.I.a Zh M e)| ≤ Λ * (charge N / scRf N ^ 2 * D₀ * (gz 4 N * (scRho N / scRf N) ^ 2 + D₀ / scRf N)) ∧
        ∫ x, Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e ^ 2 ∂(F.pairLaw L.I.a Zh M e) ≤ Λ * (charge N / F.E.ε N ^ 2 * (charge N / scRf N ^ 2) * D₀ ^ 2) ∧
        ∀ ω, |Xinc F L χ Zh M ξ C₁ ω e| ≤ Λ * sStar2 F.E N

abbrev SignedRestoreInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) : Prop :=
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → SignedOuter P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C * logScale N ^ m) Zh S M → ∀ ξ : Fin N → Pos, let X := Xinc F L χ Zh M ξ
        let w := fun e d => C' * logScale N ^ m' * (charge N / scRf N ^ 2 * (gz 2 N * cpair F L χ Zh M e d + scRf N / F.E.ε N * ((dpair F L χ Zh M e - cpair F L χ Zh M e d) * bpair F L.I.a Zh M e d)))
        (∀ C₁ C₂ : Finset (Fin n), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
          ∫ x, |X C₁ (Function.update ω e x) e - X C₂ (Function.update ω e x) e| ∂(F.pairLaw L.I.a Zh M e) ≤ ∑ d ∈ C₂.erase e, w e d) ∧
        ∀ (κ : Fin n → ℕ) (S₁ : Finset (Fin n)), ∫ ω, ∏ e ∈ S₁, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw L.I.a Zh M)) ≤
          ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w e d

end ChaosF.S7
