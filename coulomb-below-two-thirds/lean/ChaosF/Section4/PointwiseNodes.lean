module

public import ChaosF.Section4.Proofs.PointwiseDifferenceFinal
public import ChaosF.Section4.Proofs.PairDifference
public import ChaosF.Section4.Proofs.PointwiseErr
public import ChaosF.Section4.StepDefs

/-! # Part F, Section 4: the pointwise comparison `S:internal`, `S:pointwise` (L3665-3718)

Auxiliary nodes for `S4.force_difference_sum` and `S5.future_visit_error`.  The step error `R_i` is at most `2 ∑_k ∫ q|K_ε(X_i-X_k) - K_ε(\bar X_i-\bar X_k)|`, hence the bounds are stated for `Step.fdiff`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S4

/-- **The error is bounded by the force differences.** -/
theorem err_le_fdiff (T pad Cf cf : ℝ) : ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ Z : ℝ → Config N, E.Solution Z → ∀ back i,
    I.err E Z back i ≤ 2 * ∑ k ∈ Finset.univ.erase i, I.fdiff E Z (E.K N) back i k :=
  ChaosF.Proofs.err_le_fdiff_proof T pad Cf cf

/-- **`S:internal`** (L3665-3682) for one near pair on an inner step, given a bound `Δ` for its relative displacement: `∫ q|K(x_e) - K(\bar x_e)| ≪ b_e Δ`.  The kernel is `K_ε` or `K^R`. -/
theorem pair_difference (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ Z : ℝ → Config N, E.Solution Z → ∀ back, ∀ S₀ : Finset (Fin N),
      I.Prices E back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) → ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 2 →
        (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ Δ * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) →
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), I.fdiff E Z K back i j ≤ C * logScale N ^ m * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) * Δ) :=
  ChaosF.Proofs.pair_difference_proof χ hχ T pad Cf cf Cl ml

/-- **`S:pointwise`, second line** (L3711-3718), with the sources split on `S₀`: on a sublist `S₁` of the targets, for every square witness `s` on `S₀`. -/
theorem pointwise_difference (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ s : Fin N → ℝ, (∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) → let z := Z (I.from' back)
            ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m *
              (I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i + I.h ^ 2 * ∑ l ∈ S₀.erase i, I.Bker E back I.d (z i) (z l) * (s i + s l) +
                ∑ k ∈ (S₀.erase i).filter (fun k => I.near E back (z i) (z k)), (aStep N * I.pb E back (z i) (z k) ^ 2 / I.pu E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z i) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z i) (z l) / I.pr E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z k) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z k) (z l) / I.pr E back (z i) (z k))) :=
  ChaosF.Proofs.pointwise_difference_proof χ hχ T pad Cf cf a ha r hr Cl ml m₁

end S4

end ChaosF
