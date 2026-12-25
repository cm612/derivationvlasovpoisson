module

public import ChaosF.Section4.StepDefs

/-! # Part F, Section 4: the interface of the price estimates (`S:prices`)

Three probabilistic statements at the start of a step.  Simultaneously for all radii `r` and relative speeds `u`, all the pairs (resp. triples with a common
label) of slow distinct labels with `pr ≤ r`, `pu ≤ u` meet a set of labels of size `C L^m (N² h r² u⁴ + p)` (resp. `C L^m (N³ h² r² u⁴ r'² u'⁴ + p)`); and the near
degrees are at most `C L^m` outside a set of `C L^m p` labels.  The estimates `S:prices` follow from these three statements deterministically. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF

/-- Covering of the slow pairs with `pr ≤ r`, `pu ≤ u`. -/
def PrcPairCover (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
        ∀ r u : ℝ, E.ε N ≤ r → r ≤ 1 / 2 → r / I.h ≤ u → u ≤ 2 * logScale N ^ 2 →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) + likelihoodScale N) ∧
            ∀ i j : Fin N, i ≠ j → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 →
              I.pr E back (Z i) (Z j) ≤ r → I.pu E back (Z i) (Z j) ≤ u → i ∈ O ∨ j ∈ O

/-- Covering of the slow triples `(i,j,k)` with `pr ≤ r`, `pu ≤ u` for `(i,j)` and `pr ≤ r'`, `pu ≤ u'` for `(i,k)`. -/
def PrcTripleCover (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
        ∀ r u r' u' : ℝ, E.ε N ≤ r → r ≤ 1 / 2 → r / I.h ≤ u → u ≤ 2 * logScale N ^ 2 →
          E.ε N ≤ r' → r' ≤ 1 / 2 → r' / I.h ≤ u' → u' ≤ 2 * logScale N ^ 2 →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m *
              ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) + likelihoodScale N) ∧
            ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 → ‖(Z k).2‖ ≤ logScale N ^ 2 →
              I.pr E back (Z i) (Z j) ≤ r → I.pu E back (Z i) (Z j) ≤ u →
              I.pr E back (Z i) (Z k) ≤ r' → I.pu E back (Z i) (Z k) ≤ u' → i ∈ O ∨ j ∈ O ∨ k ∈ O

/-- The slow labels outside a set of `C L^m p` labels: speed at most `L²` and near degree at most `C L^m`. -/
def PrcDegree (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          (∀ i, i ∉ D → ‖(Z i).2‖ ≤ logScale N ^ 2) ∧
          ∀ i, i ∉ D → (((Dᶜ.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ C * logScale N ^ m

end ChaosF.Proofs
