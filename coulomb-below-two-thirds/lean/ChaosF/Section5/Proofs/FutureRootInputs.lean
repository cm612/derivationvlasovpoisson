module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

/-- Exact frozen pointwise theorem as an explicit input (not an axiom). -/
def FuturePointwiseInput (χ : ℝ → ℝ) (T pad Cf cf a : ℝ) (r : RunConst) (Cl : ℝ) (ml m₁ : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ s : Fin N → ℝ, (∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) → let z := Z (I.from' back)
            ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m *
              (I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i + I.h ^ 2 * ∑ l ∈ S₀.erase i, I.Bker E back I.d (z i) (z l) * (s i + s l) +
                ∑ k ∈ (S₀.erase i).filter (fun k => I.near E back (z i) (z k)), (S4.aStep N * I.pb E back (z i) (z k) ^ 2 / I.pu E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z i) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z i) (z l) / I.pr E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z k) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z k) (z l) / I.pr E back (z i) (z k)))

/-- Exact frozen unweighted-sum theorem as an explicit input. -/
def FutureForceSumInput (χ : ℝ → ℝ) (T pad Cf cf a : ℝ) (r : RunConst) (Cl : ℝ) (ml m₁ : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ back, ∑ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N)

end ChaosF.Proofs
