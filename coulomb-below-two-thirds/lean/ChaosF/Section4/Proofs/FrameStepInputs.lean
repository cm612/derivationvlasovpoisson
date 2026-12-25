module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S4

/-! The exact frozen StepNodes propositions, passed explicitly so the
assembly has no dependency cycle and no unproved axiom. -/

def FrameInnerListsInput : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) ,
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        ∃ S₀ S : Finset (Fin N), InnerLists (R.inner E Z te j) E χ Z (C * logScale N ^ m) m₁ S₀ S

def FrameForceDifferenceInput : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) ,
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ back, ∑ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N)

def FrameWorkSignedInput : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) ,
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |(I.work E (nearK E χ N) S' Z - I.work E (nearK E χ N) S' (I.ref E Z back)) - I.signedWork E Z (nearK E χ N) back S'| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

def FrameSignedTripleInput : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) ,
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |I.signedWork E Z (nearK E χ N) back S' - I.tripleSum E χ (nearK E χ N) (E.ε N * powScale (-10350) N) (Step.dFlat N) back (fun _ _ => 1) (Z (I.from' back)) S'| ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

def FrameTripleTestInput : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a) ,
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Inner → I.InTime T → ∀ back, ∀ K : Pos → Pos, (∃ g : ℝ → ℝ, ∀ x, K x = g ‖x‖ • x) → ContDiffOn ℝ 2 K {x | x ≠ 0} → (∀ x, 2 < ‖x‖ → K x = 0) →
        (∀ x, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ CK * (if ‖x‖ ≤ E.ε N then E.ε N ^ (-3 : ℝ) * (E.ε N / ‖x‖) ^ (1 + sigmaStar) else ‖x‖ ^ (-3 : ℝ))) →
      ∀ g : Phase → Phase → ℝ, Measurable (Function.uncurry g) → (∀ z z', g z z' = g z' z) → (∀ z z', |g z z'| ≤ 1) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
          |I.tripleSum E χ K (E.ε N * powScale (-10350) N) (Step.dFlat N) back g Z S| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

def FrameContactListsInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) ,
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let I := R.inner E Z te j
        let Λ := C * logScale N ^ m
        (∀ i, i ∉ I.J → ∀ u ∈ Icc I.a I.b, ∀ back, ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ Step.regErr C N ∧
          ‖(Z u i).1 - ((Z (I.from' back) i).1 + (u - I.from' back) • (Z (I.from' back) i).2)‖ ≤ Step.regErr C N) ∧
        (∃ Ex : Finset (Fin N), (Ex.card : ℝ) ≤ Λ * likelihoodScale N ∧ ∀ i, i ∉ I.J → i ∉ Ex →
          (I.regComp Z i).card ≤ m₁ ∧ ∀ u ∈ Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2) ∧
        ((I.touched Z).card : ℝ) ≤ Λ * pPlus (scH N) N ∧
        ∃ S : Finset (Fin N), I.IsContactList E Z (Step.regErr C N) Λ m₁ S

end ChaosF.Proofs
