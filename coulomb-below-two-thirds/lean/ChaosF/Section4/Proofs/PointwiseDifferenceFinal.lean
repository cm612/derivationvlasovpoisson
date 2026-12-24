module
public import ChaosF.Section4.Proofs.PointwiseDifference
public import ChaosF.Section4.Proofs.RatioBound

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Exact frozen statement, using the now-rechecked ratio lemma
with no extra inputs. -/
theorem pointwise_difference_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ s : Fin N → ℝ, (∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) → let z := Z (I.from' back)
            ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m *
              (I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i + I.h ^ 2 * ∑ l ∈ S₀.erase i, I.Bker E back I.d (z i) (z l) * (s i + s l) +
                ∑ k ∈ (S₀.erase i).filter (fun k => I.near E back (z i) (z k)), (S4.aStep N * I.pb E back (z i) (z k) ^ 2 / I.pu E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z i) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z i) (z l) / I.pr E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z k) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z k) (z l) / I.pr E back (z i) (z k))) :=
  pointwise_difference_of_ratio χ hχ T pad Cf cf a ha r hr Cl ml m₁
    (ratio_bound_of_half χ hχ T pad Cf cf Cl ml m₁)

end ChaosF.Proofs
