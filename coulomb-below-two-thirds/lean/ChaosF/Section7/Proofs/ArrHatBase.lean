module

public import ChaosF.Section7.Proofs.ArrHatDefs

/-! # Intermediate test retaining the coarse list -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

def arr_hat_Base (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (χ : ℝ → ℝ) (Q : arr_hat_Query) : Prop :=
  ∀ (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (C₀ : ℝ) (m₀ : ℕ), 0 < C₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N →
        OutRestart P F L (Cl * logScale N ^ ml) →
        F.OffGood N L.I.a (a+1) fun Zh ξ =>
          let Z := shift Zh ξ
          ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z →
          (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ S S' : Finset (Fin N), S ⊆ S₀ → (∀ i ∈ S, i ∉ O) → S ⊆ S' →
              F.Coarse L.I.a Z 20 (C₀ * logScale N ^ m₀) S' →
              ∀ Λ₁ : ℝ, C * logScale N ^ m ≤ Λ₁ → Q F L Z (arr_hat_y F L χ Zh Z) (Ct * logScale N ^ mt) Λ₁ c S₀ S

end ChaosF.Proofs
