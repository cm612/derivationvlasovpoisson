module

public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section4.Proofs.TrpPassTop
public import ChaosF.Section4.Proofs.TrpCtrTop
public import ChaosF.Section4.Proofs.TrpMeanFin

/-! # `signed:main` for independent marks (L4001-4128): the frozen statement `S4.triple_sum_test` -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset ChaosF.S4

/-- The passage between lists, the centred part and the mean part, each at confidence `a + 3`. -/
theorem triple_sum_test_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Inner → I.InTime T → ∀ back, ∀ K : Pos → Pos, (∃ g : ℝ → ℝ, ∀ x, K x = g ‖x‖ • x) → ContDiffOn ℝ 2 K {x | x ≠ 0} → (∀ x, 2 < ‖x‖ → K x = 0) →
        (∀ x, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ CK * (if ‖x‖ ≤ E.ε N then E.ε N ^ (-3 : ℝ) * (E.ε N / ‖x‖) ^ (1 + sigmaStar) else ‖x‖ ^ (-3 : ℝ))) →
      ∀ g : Phase → Phase → ℝ, Measurable (Function.uncurry g) → (∀ z z', g z z' = g z' z) → (∀ z z', |g z z'| ≤ 1) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
          |I.tripleSum E χ K (E.ε N * powScale (-10350) N) (Step.dFlat N) back g Z S| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  triple_sum_test_of hχ T pad Cf cf a CK ha
    (trp_pass_stmt χ hχ T pad Cf cf (a + 3) (max CK 1) (by linarith) (le_trans zero_le_one (le_max_right _ _)))
    (trp_centred_stmt χ hχ T pad Cf cf (a + 3) (max CK 1) (by linarith) (le_trans zero_le_one (le_max_right _ _)))
    (trp_mean_stmt χ hχ T pad Cf cf (a + 3) (max CK 1) (by linarith) (le_trans zero_le_one (le_max_right _ _)))

end ChaosF.Proofs
