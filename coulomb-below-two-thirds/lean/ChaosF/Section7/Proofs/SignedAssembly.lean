module

public import ChaosF.Section7.Proofs.SignedSum
public import ChaosF.Section7.Proofs.SignedSupport
public import ChaosF.Section7.Proofs.SignedMeasurable

@[expose] public section

namespace ChaosF.S7

open S6 Set

/-- The signed assembly now needs only the listed probabilistic estimates,
the derivative node (used at order zero), and the canonical-list transfer. -/
theorem signed_sum_conditional (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ)
    (hOffset : MatchingOffsetInput P hP Bs T pad Cf cf)
    (hMatchings : SignedMatchingsInput P Bs T pad Cf cf χ hP hχ (A+4) (by linarith) Cl ml)
    (hMean : ∀ C m, SignedMeanInput P Bs T pad Cf cf χ hP hχ (A+4) (by linarith) C m Cl ml)
    (hRestore : ∀ C m, SignedRestoreInput P Bs T pad Cf cf χ hP hχ (A+4) (by linarith) C m Cl ml)
    (hDeriv : SignedDerivInput P Bs T pad Cf cf χ (A+4) Cl ml)
    (hCanon : SignedCanonInput P Bs T pad Cf cf A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N →
      SignedOuter P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ => ∃ S : Finset (Fin N),
        (Sᶜ.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
        S ⊆ F.canon L.I.a (shift Zh ξ) A m₁ ∧
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (shift Zh ξ) i j| ≤ tiny L c :=
  signed_sum_proof P hP Bs T pad Cf cf χ hχ A hA Cl ml hOffset hMatchings hMean hRestore
    (signed_support_proof P hP Bs T pad Cf cf χ (A+4) (by linarith) Cl ml hDeriv)
    (fun F _ L hF hL => signed_incr_measurable P hP Bs T pad Cf cf χ hχ F L hF hL.1)
    hCanon

end ChaosF.S7
