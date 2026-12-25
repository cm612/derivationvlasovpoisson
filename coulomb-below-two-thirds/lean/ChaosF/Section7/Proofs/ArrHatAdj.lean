module

public import ChaosF.Section7.Proofs.ArrHatDefs

/-! # Coarse adjacency for shifted fine pairs -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

def arr_hat_Adj (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
    F.Setup L.I.a P Bs T pad Cf cf N →
    (∃ R, OutRestart P F L R) → F.OffGood N L.I.a a fun Zh ξ =>
      let Z := shift Zh ξ
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
      ∀ z ≤ scRho N, ∀ i ∉ O, ∀ j ∉ O, Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') i j →
        j ∈ F.ccomp L.I.a Z 20 i ∧ i ∈ F.ccomp L.I.a Z 20 j

end ChaosF.Proofs
