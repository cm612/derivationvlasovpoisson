module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped Interval
/-- Exact checked ratio_bound_of_half interface with ratioHalf
expanded to avoid importing a frozen root. -/
def PointwiseRatioInput (χ : ℝ→ℝ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) →
        (∀ t∈Icc I.a I.b, (∀ v∈uIcc (I.from' back) t,∀ i∈S,∀ j∈S,i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ‖((Z v i).1-(Z v j).1)-((I.ref E Z back v i).1-(I.ref E Z back v j).1)‖ ≤ max (E.ε N) ‖(I.ref E Z back v i).1-(I.ref E Z back v j).1‖/2)) →
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
        ∀ a₁ : ℝ, I.h ^ 2 * a₁ ≤ powScale (-30) N * I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) →
          (∀ l ∈ ({i, j} : Finset (Fin N)), ∀ t ∈ Icc I.a I.b, ‖∫ u in (I.from' back)..t, (t - u) • (∑ k ∈ Finset.univ.erase l, charge N • outForce χ E.ζ (E.ε N) I.d ((Z u l).1 - (Z u k).1) -
            RepulsiveChaos.E E.f u (I.ref E Z back u l).1)‖ ≤ I.h ^ 2 * a₁) →
          let z := Z (I.from' back) i
          let z' := Z (I.from' back) j
          (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ C * logScale N ^ m * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ *
            (I.h ^ 2 * a₁ / I.pr E back z z' + I.pb E back z z' / I.pu E back z z' +
              ∑ l ∈ ({i, j} : Finset (Fin N)), ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d), I.h * I.pb E back (Z (I.from' back) l) (Z (I.from' back) k) / I.pr E back z z'))
end ChaosF.Proofs
