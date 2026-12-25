module
public import ChaosF.Section4.Proofs.TrpKer
public import ChaosF.Section4.Proofs.TrpCen

/-! # `triple_sum_test`: the decomposition into three independent estimates and the assembly

`triple_sum_test_of : TrpPassStmt → TrpCentredStmt → TrpMeanStmt → (statement of S4.triple_sum_test)`.
Each estimate has its own event and its own minimal set `D₀` of omitted labels (with constants independent of the allowance `(C', m')`), and holds for all larger sets;
hence they can be proved separately. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- One summand `(i,j)` of the triple sum, with the form `A` in place of `g H`; the sources are all `k ∉ {i,j}`. -/
noncomputable def trpT {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (A : ℝ → Pos →L[ℝ] ℝ)
    (Z : Config N) (i j : Fin N) : ℝ :=
  I.h * ∫ t, A t (trpP I E χ back ((univ.erase i).erase j) Z t i) ∂(trpNu I)

/-- The full, the mean and the centred sums over the list `G`. -/
noncomputable def trpFull {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (Z : Config N) (G : Finset (Fin N)) : ℝ :=
  ∑ i ∈ G, ∑ j ∈ G.erase i, trpT I E χ back (fun t => trpM I E χ K back g t (Z i) (Z j)) Z i j

noncomputable def trpMeanSum {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (Z : Config N) (G : Finset (Fin N)) : ℝ :=
  ∑ i ∈ G, ∑ j ∈ G.erase i, trpT I E χ back
    (fun t => trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)) Z i j

noncomputable def trpCentredSum {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (Z : Config N) (G : Finset (Fin N)) : ℝ :=
  ∑ i ∈ G, ∑ j ∈ G.erase i, trpT I E χ back
    (fun t => trpM I E χ K back g t (Z i) (Z j) -
      trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)) Z i j

/-- The hypotheses of the test, on the data of one `N`. -/
structure TrpHyp {N : ℕ} (I : Step N) (E : Env) (T CK : ℝ) (K : Pos → Pos) (g : Phase → Phase → ℝ) : Prop where
  inner : I.Inner
  time : I.InTime T
  kernel : TrpKernel (E.ε N) CK K
  meas : Measurable (Function.uncurry g)
  symm : ∀ z z', g z z' = g z' z
  bound : ∀ z z', |g z z'| ≤ 1

/-- **Passage from the list `S` to the list `Dᶜ`** (L4059-4075). -/
def TrpPassStmt (χ : ℝ → ℝ) (T pad Cf cf a CK : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ), TrpHyp I E T CK K g →
    ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D₀ : Finset (Fin N),
      (D₀.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ D, D₀ ⊆ D → ∀ S ⊆ Dᶜ,
        (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
        |trpFull I E χ K back g Z S - trpFull I E χ K back g Z Dᶜ| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

/-- **The centred part** (L4077-4107): colouring and conditional concentration (`trp_cen`). -/
def TrpCentredStmt (χ : ℝ → ℝ) (T pad Cf cf a CK : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ), TrpHyp I E T CK K g →
    ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D₀ : Finset (Fin N),
      (D₀.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ D, D₀ ⊆ D →
        (D.card : ℝ) ≤ C' * logScale N ^ m' * likelihoodScale N →
        |trpCentredSum I E χ K back g Z Dᶜ| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

/-- **The mean part** (L4109-4127): two-body estimate (`trp_mean`). -/
def TrpMeanStmt (χ : ℝ → ℝ) (T pad Cf cf a CK : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ), TrpHyp I E T CK K g →
    ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D₀ : Finset (Fin N),
      (D₀.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ D, D₀ ⊆ D →
        (D.card : ℝ) ≤ C' * logScale N ^ m' * likelihoodScale N →
        |trpMeanSum I E χ K back g Z Dᶜ| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

end ChaosF.Proofs
