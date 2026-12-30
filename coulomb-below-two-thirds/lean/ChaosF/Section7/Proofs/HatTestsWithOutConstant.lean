module

public import ChaosF.Section7.Proofs.HatTestsWithCompletePropagation
public import ChaosF.Section7.Proofs.HatTestsOutAssembly
public import ChaosF.Section7.Proofs.OutOHatConstant

/-! # Common translated witness with the exact exterior constant -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- Insert Team C’s translated constant field. The other three
exterior fields remain as exact explicit inputs. -/
theorem w2_hat_tests_with_out_constant (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) (κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hTail : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_outTail κ χ))
    (hNear : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_outNear κ))
    (hMat : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_outMat κ))
    (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; let y := fun i j t => ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) → RList F L false Z (Cl * logScale N ^ ml) S₀ →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
            ArrTests F L χ false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S ∧ OutTests F L χ false Z y κ (Ct * logScale N ^ mt) c S₀ S := by
  apply w2_hat_tests_with_complete_propagation P Bs T pad Cf cf χ hP hχ κ a hκ ha _ Cl ml Ct mt
  intro b hb
  have hβ : 0 < b+1+1 := by linarith
  apply w2_hat_out_assemble (hTail _ hβ) _ (hNear _ hβ) (hMat _ hβ)
  apply w2_hat_on_to_assembly
  exact
    out_o_hat_constant P hP Bs T pad Cf cf κ (b+1+1) χ hχ hκ hβ

end ChaosF.Proofs
