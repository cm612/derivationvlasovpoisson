module

public import ChaosF.Section7.Proofs.HatTestsWithPartnerExt
public import ChaosF.Section7.Proofs.ArrHatSlow
public import ChaosF.Section7.Proofs.ArrHatFourth
public import ChaosF.Section7.Proofs.ArrHatThird

/-! # Common translated witness with the checked slow, fourth and third marker fields -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- Insert three checked marker fields into the same deletion witness. The
remaining team inputs keep their exact types and confidence parameters. -/
theorem w2_hat_tests_with_markers (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) (κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hOut : ∀ a > 0, w2_hat_AssemblyOn P Bs T pad Cf cf a χ fun F L Z y Λ _ c S₀ S =>
      OutTests F L χ false Z y κ Λ c S₀ S)
    (hpropNear : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propNear κ χ))
    (hpropRepeated : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propRepeated κ χ))
    (hmarkPartner : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markPartner κ))
    (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; let y := fun i j t => ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) → RList F L false Z (Cl * logScale N ^ ml) S₀ →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
            ArrTests F L χ false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S ∧ OutTests F L χ false Z y κ (Ct * logScale N ^ mt) c S₀ S :=
  w2_hat_tests_with_partner_ext P Bs T pad Cf cf χ hP hχ κ a hκ ha hOut hpropNear hpropRepeated
    (fun b hb => arr_hat_marker_slow P hP Bs T pad Cf cf κ b χ hχ hκ hb)
    (fun b hb => arr_hat_marker_fourth P hP Bs T pad Cf cf κ b χ hχ hκ hb)
    (fun b hb => arr_hat_marker_third P hP Bs T pad Cf cf κ b χ hχ hκ hb)
    hmarkPartner Cl ml Ct mt

end ChaosF.Proofs
