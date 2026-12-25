module

public import ChaosF.Section7.OuterDefs

/-! # Inputs to the two longer-step assemblies -/

@[expose] public section
namespace ChaosF.Proofs
open Set S7 MeasureTheory Classical

def out_Input_small_pair_exterior : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ),
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T → I.P ≤ Cl * logScale N ^ ml * pPlus I.h N →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ S₀ : Finset (Fin N), I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (Cl * logScale N ^ ml) m₁ S₀ → ∀ back, SmallTests E I back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) →
        (∀ u ∈ Icc I.a I.b, ∀ i, let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
          ‖∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) r₀ ((I.ref E Z back u i).1 - (I.ref E Z back u k).1) - ChaosF.E E.f u (I.ref E Z back u i).1‖ ≤ Cl * r₀) →
        ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Small E I back (Z (I.from' back) i) (Z (I.from' back) j) → Isolated E I Z S₀ i →
          ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤ powScale (-40) N * I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)

def out_Input_small_pair_tests : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N * (I.h / scH N)) ∧ SmallTests E I back (C * logScale N ^ m) Dᶜ Z

def out_Input_long_contacts : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ (jo : ℕ) (J : Finset (Fin N)) (I : Step N), IsLong R E Z te J jo I → Inherited E Z I (outU R E Z te jo) c₀ (Cl * logScale N ^ ml) →
        ∃ S : Finset (Fin N), I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (C * logScale N ^ m) m₁ S

def out_Input_gap_tests : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        (∀ i ∈ Dᶜ, ∀ l ∈ Dᶜ, i ≠ l → ∀ y, scrr N ≤ y → I.pr E back (Z i) (Z l) ≤ y → scZ0 N ≤ y * max (y / I.h) ‖(Z i).2 - (Z l).2‖) ∧
        ∀ i ∈ Dᶜ, ∑ l ∈ Finset.univ.erase i, min 1 (I.Bker E back (scrr N) (Z i) (Z l)) ≤ C * logScale N ^ m ∧ ∑ l ∈ Dᶜ.erase i, min 1 (I.Bker E back (scrr N) (Z l) (Z i)) ≤ C * logScale N ^ m

def out_Input_far_impulse_test : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a Cl : ℝ) (ha : 0 < a) (ml : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ S : Finset (Fin N), SmallTests E I back (Cl * logScale N ^ ml) S Z → ∀ i ∈ S,
        (∀ k, k ∉ S → ∀ u ∈ Icc I.a I.b, I.h ≤ ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖) → ∀ t ∈ Icc I.a I.b, ‖farImp E I χ (scD N) back Z t i‖ ≤ C * logScale N ^ m * (I.h * scD N)

def out_Input_inner_step_list : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        ∃ S₀ : Finset (Fin N), StepList (R.inner E Z te j) E χ Z c (C * logScale N ^ m) m₁ S₀

def out_Input_aux_lists : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te, ∀ k : ℕ, (auxStep R E Z te ∅ jo k).a < (auxStep R E Z te ∅ jo k).b →
        ∃ J S₁ S₀ : Finset (Fin N), Inherited E Z (auxStep R E Z te J jo k) (outU R E Z te jo) c (C * logScale N ^ m) ∧ LongLists (auxStep R E Z te J jo k) E χ Z c (C * logScale N ^ m) m₁ S₁ S₀

def out_Input_long_lists : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te,
        ∃ J S₁ S₀ : Finset (Fin N), Inherited E Z (outStep R E Z te J jo) (outU R E Z te jo) c (C * logScale N ^ m) ∧ LongLists (outStep R E Z te J jo) E χ Z c (C * logScale N ^ m) m₁ S₁ S₀

end ChaosF.Proofs
