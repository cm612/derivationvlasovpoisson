module
public import ChaosF.Section5.MidDefs
public import ChaosF.Section4.Proofs.FrameStepInputs
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical

def MidSplitInput : Prop :=
    ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ),
    ∃ (Bs' : ℕ → ℝ) (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
      ∃ (n : ℕ) (Qs : Fin n → Piece), (n : ℝ) ≤ C * logScale N ^ 2 ∧ (∀ l, (Qs l).Ok N Bs') ∧ ∀ t ∈ Icc 0 T, ∀ z z' : Phase,
        |primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t z z' - ∑ l, (Qs l).P E N t z z'| ≤ (N : ℝ) ^ (-3 : ℝ)

def MidPieceEndpointInput : Prop :=
    ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |pairSum S' (Q.P E N I.b) (Z I.b) - pairSum S' (Q.P E N I.b) (fin I E Z false)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

end ChaosF.Proofs
