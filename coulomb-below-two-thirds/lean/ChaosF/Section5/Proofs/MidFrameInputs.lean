module
public import ChaosF.Section5.MidDefs
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical

def FrameCanonListsInput : Prop :=
    ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∃ canon : ℝ → Config N → Finset (Fin N), ∀ t ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G,
          let P := primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t
          let B := primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) t
          (((canon t Z)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N) ∧ |pairSum (canon t Z) P Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) ∧
          (∀ S' ⊆ canon t Z, (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → |pairSum S' P Z - pairSum (canon t Z) P Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
          ∀ S' : Finset (Fin N), (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → |pairSum S' B Z| ≤ (N : ℝ) ^ (-c) * likelihoodScale N

def FrameMidTransportInput : Prop :=
    ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ),
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ I : Step N, I.InTime T →
      ∀ (Z : ℝ → Config N) (S : Finset (Fin N)),
        I.work E (midK χ Kt N) S (I.ref E Z false) = pairSum S (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.a) (Z I.a) -
          pairSum S (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (fin I E Z false) +
          ∫ u in I.a..I.b, pairSum S (primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) u) (I.ref E Z false u)

def FrameMidEndpointInput : Prop :=
    ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
          ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
            |pairSum S' (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (Z I.b) - pairSum S' (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (fin I E Z false)| ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

end ChaosF.Proofs
