module

public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section3.Proofs.ParamsAdmissible
public import ChaosF.Section3.Proofs.GtFinal
import ChaosF.Section3.GroupsDefs

/-! # Part F, Section 3: the three classes of groups and their tests (L1218-1492; nodes F-G1, F-G6 to F-G9) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

/-- The hypotheses `ad:parameters` and the scale inequality in `ad:count` hold for the scales of the table, uniformly in `β` and in `k ≍ p` (L1194-1216, L1478-1482). -/
theorem params_admissible (C₁ : ℝ) (hC₁ : 1 ≤ C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
      (params β N k).Admissible N c C₁ m ∧
      ∀ V, sc eWr N ≤ V → V ≤ 2 * (params β N k).Rmax N →
        sc eH N * markMean (params β N k) N V / ((params β N k).HV N V * (params β N k).crowd N V) ≤ (N : ℝ) ^ (-c) :=
  ChaosF.Proofs.params_admissible_proof C₁ hC₁

/-- One mark tests (L1246-1257): for a fixed mark `z'`, the probability that the reference of an independent mark meets the reference of `z'` within `10 r` at relative speed at most
`20 V` during `[0,2H]` is `O(H r² V⁴)`, if `r ≤ V H`, `V ≤ 1`, `H ≤ 1`. -/
theorem meet_probability (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ r V : ℝ, 0 < r → V ≤ 1 → r ≤ V * sc eH N → ∀ z' : Phase,
        markLaw f t₀ {z | Meet φ N t₀ r V z z'} ≤ ENNReal.ofReal (C * sc eH N * r ^ 2 * V ^ 4) :=
  let ⟨C, hC, N₀, h⟩ := ChaosF.Proofs.meet_probability_proof T pad Cf cf
  ⟨C, hC, N₀, fun f hf => h f hf.toBaseData⟩

/-- **The three classes of groups**: outside an exceptional event of the prescribed confidence there is a union `O` of groups with `O_a(p)` labels such that every test holds for the
labels outside `O`, and also outside any larger union of groups `O'` (with the classes recomputed).  Later omissions of whole groups therefore keep all tests.  The bound `m₀`
of the sizes and the constant `C_a` do not depend on the constant `C₁` in `k ≤ C₁ p` (it is `C_*`, chosen after them). -/
theorem groups_tests (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ K C₁ : ℝ, 0 < K → 1 ≤ C₁ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          GroupClosed φ t₀ Z O ∧ ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → RefTests φ t₀ β k Z m₀ K C O' :=
  ChaosF.Proofs.groups_tests_proof T pad Cf cf a ha

end S3

end ChaosF
