module

public import ChaosF.Section7.Proofs.OutOHatNear

/-! # Near-field term with the exponent chosen in the translated witness -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

def out_o_hat_Near (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ _ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N *
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
        Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E false (Z i) (Z l) ≤ Λ * rr L),
            bn F L false Z S₀ i l +
           ∑ l ∈ (S₀.erase k).filter (fun l => L.I.pr F.E false (Z k) (Z l) ≤ Λ * rr L),
            bn F L false Z S₀ k l) ≤ tiny L c

theorem out_o_hat_near (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a)
    (hf : arr_hat_On P Bs T pad Cf cf (a+1+1) χ (out_o_hat_Partner κ)) :
    arr_hat_On P Bs T pad Cf cf a χ (out_o_hat_Near κ) := by
  intro Cl ml Ct mt
  obtain ⟨C,_,hC,_,m,n,h⟩ := out_o_hat_near_test P hP Bs T pad Cf cf κ a χ hχ hκ ha hf Cl ml Ct mt
  exact ⟨C,eta,hC,by norm_num [eta],m,n,h⟩

theorem out_o_hat_near_one (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a)
    (hf : arr_hat_On P Bs T pad Cf cf (a+1+1) χ (out_o_hat_Partner κ)) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ _ _ S₀ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), scTau L.nn * ∑ i ∈ S,
        ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E false (Z i) (Z j)),
          Ww F L false Z y κ z (Icc L.I.b L.T') i j *
            ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
              out_o_near_term F L false Z S₀ 1 i j k ≤ tiny L eta := by
  intro Cl ml Ct mt
  simpa only [pow_zero,mul_one] using out_o_hat_near_test P hP Bs T pad Cf cf κ a χ hχ hκ ha hf Cl ml 1 0

end ChaosF.Proofs
