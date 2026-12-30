module

public import ChaosF.Section7.Proofs.HatTestsMatrixPrior

/-! # Exact frozen result type after supplying StrongEdges and the matrix proof -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- Conditional closing term in the exact type of the frozen `hat_tests`.
StrongEdges and the matrix proof are supplied; the latter reuses the exact earlier propagated clauses. -/
theorem w2_hat_tests_with_matrix (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) (κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hOut : ∀ a > 0, w2_hat_AssemblyOn P Bs T pad Cf cf a χ fun F L Z y Λ _ c S₀ S =>
      OutTests F L χ false Z y κ Λ c S₀ S)
    (hpropExt : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propExt κ χ))
    (hpropNear : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propNear κ χ))
    (hpropPartner : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propPartner κ χ))
    (hpropRepeated : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propRepeated κ χ))
    (hmarkSlow : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markSlow κ))
    (hmarkFourth : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markFourth κ))
    (hmarkThird : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markThird κ))
    (hmarkPartner : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markPartner κ))
    (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; let y := fun i j t => ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) → RList F L false Z (Cl * logScale N ^ ml) S₀ →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
            ArrTests F L χ false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S ∧ OutTests F L χ false Z y κ (Ct * logScale N ^ mt) c S₀ S :=
  w2_hat_tests_with_strong P Bs T pad Cf cf χ hP hχ κ a hκ ha hOut
    hpropExt hpropNear hpropPartner hpropRepeated
    (fun b hb => w2_hat_matrix_field P hP Bs T pad Cf cf κ b hκ hb χ hχ
      (fun e he => w2_hat_on_to_assembly (hpropNear e he))
      (fun e he => w2_hat_on_to_assembly (hpropPartner e he))
      (fun e he => w2_hat_on_to_assembly (hpropRepeated e he)))
    hmarkSlow hmarkFourth hmarkThird hmarkPartner Cl ml Ct mt

end ChaosF.Proofs
