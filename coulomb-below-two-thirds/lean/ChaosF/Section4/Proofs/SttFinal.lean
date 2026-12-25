module

public import ChaosF.Section4.Proofs.SttTop
public import ChaosF.Section4.Proofs.SttA
public import ChaosF.Section4.Proofs.SttLd
public import ChaosF.Section4.Proofs.SttM
public import ChaosF.Section4.Proofs.SttS
public import ChaosF.Section4.Proofs.SttN
public import ChaosF.Section4.Proofs.SttX
public import ChaosF.Section4.Proofs.SttFg

/-! # `signed_to_triple`: the closure from `stt_assembly` and the pieces -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

/-- **Reduction to the triple sum `signed:main`** (L3884-3998): the statement of `ChaosF.S4.signed_to_triple`. -/
theorem signed_to_triple_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |I.signedWork E Z (nearK E χ N) back S' - I.tripleSum E χ (nearK E χ N) (E.ε N * powScale (-10350) N) (Step.dFlat N) back (fun _ _ => 1) (Z (I.from' back)) S'| ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  stt_assembly χ hχ T pad Cf cf a ha r hr Cl ml m₁ (stt_identity χ hχ pad Cf cf) (stt_linPiece χ hχ T pad Cf cf r)
    (stt_meanPiece χ hχ T pad Cf cf r hr) (stt_srcPiece χ hχ T pad Cf cf r)
    (stt_innPiece χ hχ T pad Cf cf r) (stt_extPiece χ hχ T pad Cf cf r)

end ChaosF.Proofs
