module

public import ChaosF.Section7.Proofs.ArrHatBase
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.ArrCoarse

/-! Supply the coarse lists and join the exceptional sets for the translated tests. -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem arr_hat_assemble {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ} {χ : ℝ → ℝ}
    {Q : arr_hat_Query} (hP : P.Ok) (ha : 0<a)
    (hQ : arr_hat_Base P Bs T pad Cf cf a χ Q) :
    arr_hat_On P Bs T pad Cf cf a χ Q := by
  intro Cl ml Ct mt
  obtain ⟨C₀, c₀, hC₀, _, m₀, N₁, hco⟩ :=
    arr_coarse P hP Bs T pad Cf cf (2*(a+1)) (by linarith) Cl ml Ct mt
  obtain ⟨C, c, hC, hc, m, N₂, hbase⟩ := hQ Cl ml Ct mt C₀ m₀ hC₀
  let m' := max m m₀
  refine ⟨C + C₀, c, add_pos hC hC₀, hc, m', max N₁ (max N₂ 3), ?_⟩
  intro F N L hN hsetup hout
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hN₃ : 3 ≤ N := by omega
  have hp : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hlog := (tasm_logScale N hN₃).1
  obtain ⟨G, hG, hGco⟩ := hco F N L false hN₁ hsetup hout.1
  have hlift := arr_hat_lift (a := a+1) hP hsetup hG
  have hboth := arr_hat_inter hp hlift (hbase F N L hN₂ hsetup hout)
  refine arr_hat_mono hboth ?_
  intro Zh ξ hh
  obtain ⟨hz, htest⟩ := hh
  dsimp only at htest ⊢
  intro S₀ hprice hrow
  obtain ⟨O₀, hO₀, hcoarse⟩ := hGco (shift Zh ξ) hz S₀ hprice hrow
  obtain ⟨O, hO, htests⟩ := htest S₀ hprice hrow
  have hcm : C * logScale N ^ m ≤ C * logScale N ^ m' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_left _ _)) hC.le
  have hc₀m : C₀ * logScale N ^ m₀ ≤ C₀ * logScale N ^ m' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_right _ _)) hC₀.le
  refine ⟨O₀ ∪ O, ?_, ?_⟩
  · calc
      ((O₀ ∪ O).card:ℝ) ≤ (O₀.card:ℝ) + O.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ (C₀ * logScale N ^ m₀ + C * logScale N ^ m) * likelihoodScale N := by
        rw [add_mul]
        exact add_le_add hO₀ hO
      _ ≤ _ := by
        rw [add_mul C C₀, add_comm (C * logScale N ^ m')]
        exact mul_le_mul_of_nonneg_right (add_le_add hc₀m hcm) (zero_le_one.trans hp)
  · intro S hS
    have hsub : S ⊆ S₀ := fun i hi => (Finset.mem_sdiff.mp (hS hi)).1
    have hclean : S ⊆ S₀ \ O₀ := fun i hi =>
      Finset.mem_sdiff.mpr ⟨hsub hi, fun ho => (Finset.mem_sdiff.mp (hS hi)).2
        (Finset.mem_union_left _ ho)⟩
    obtain ⟨S', hSS', hS'⟩ := hcoarse S hclean
    refine htests S S' hsub (fun i hi ho => (Finset.mem_sdiff.mp (hS hi)).2
      (Finset.mem_union_right _ ho)) hSS' hS' _ ?_
    exact hcm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₀.le)
      (pow_nonneg (zero_le_one.trans hlog) _))

end ChaosF.Proofs
