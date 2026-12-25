module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The two frozen price tests; their proofs can be supplied independently
to the inner-list assembly. No theorem of StepNodes is imported. -/
def ContactNearPricesInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N * (I.h / scH N)) ∧ I.Prices E back (C * logScale N ^ m) Dᶜ Z

def ContactInnerPricesInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ I.InnerPrices E back (C * logScale N ^ m) Dᶜ Z

end ChaosF.Proofs
