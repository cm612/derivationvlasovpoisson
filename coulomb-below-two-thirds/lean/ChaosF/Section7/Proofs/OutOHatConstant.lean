module

public import ChaosF.Section7.Proofs.OutOLinear
public import ChaosF.Section7.Proofs.OutOHatUnit
public import ChaosF.Section7.Proofs.OutOConstant

/-! # Constant term in the translated exterior test -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

theorem out_o_hat_constant (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ _ c _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        scTau L.nn * out_o_sum F L false Z y κ z S (fun _ _ _ => L.I.h*scRf L.nn) ≤ tiny L c := by
  intro Cl ml Ct mt
  obtain ⟨C,_,hC,_,m,n,hu⟩ :=
    out_o_hat_unit P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt
  obtain ⟨n',hconst⟩ := out_o_constant C m
  refine ⟨C,eta,hC,by norm_num [eta],m,n+n',?_⟩
  intro F N L hN h ho
  refine arr_hat_mono (hu F N L (by omega) h ho) ?_
  intro Zh ξ hZ Z S₀ hp hr
  obtain ⟨O,hO,hret⟩ := hZ S₀ hp hr
  exact ⟨O,hO,fun S hS => hconst (by omega) F L false Z _ κ S ho.2.1 (hret S hS)⟩

end ChaosF.Proofs
