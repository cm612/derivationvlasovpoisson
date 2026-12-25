module
public import ChaosF.Section4.Proofs.ForceDifferenceSum
public import ChaosF.Section4.Proofs.PairDifference

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Frozen node, now with the independently verified pair estimate. -/
theorem force_difference_sum_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), ChaosF.S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ back, ∑ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N) :=
  ChaosF.Proofs.force_difference_sum_of_pair χ hχ T pad Cf cf a ha r hr Cl ml m₁
    (ChaosF.Proofs.pair_difference_proof χ hχ T pad Cf cf Cl ml)
end ChaosF.Proofs
