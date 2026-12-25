module

public import ChaosF.Section7.Proofs.HatTestsAllMarkers
public import ChaosF.Section7.Proofs.HatPropNearFinal
public import ChaosF.Section7.Proofs.HatPropRepeatFinal

/-! # Common translated witness with all propagation clauses -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- Insert the translated near and repeated fields into the common witness.
Only the translated exterior-error tests remain. -/
theorem w2_hat_tests_with_complete_propagation (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) (κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hOut : ∀ a > 0, w2_hat_AssemblyOn P Bs T pad Cf cf a χ fun F L Z y Λ _ c S₀ S =>
      OutTests F L χ false Z y κ Λ c S₀ S)
    (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; let y := fun i j t => ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) → RList F L false Z (Cl * logScale N ^ ml) S₀ →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
            ArrTests F L χ false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S ∧ OutTests F L χ false Z y κ (Ct * logScale N ^ mt) c S₀ S :=
  w2_hat_tests_with_all_markers P Bs T pad Cf cf χ hP hχ κ a hκ ha hOut
    (fun b hb => w2_hat_prop_near P hP Bs T pad Cf cf κ b χ hχ hκ hb)
    (fun b hb => w2_hat_prop_repeated P hP Bs T pad Cf cf κ b χ hχ hκ hb)
    Cl ml Ct mt

end ChaosF.Proofs
