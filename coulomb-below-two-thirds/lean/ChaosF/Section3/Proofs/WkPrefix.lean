module

public import ChaosF.Section3.Proofs.WkData

/-! # Part F, work estimates: the stress bounds of Part D under the tent occupation (prefix `wk_`)

The prefix input of Part D, with a free exponent `δ'` in `(σ/2, δ/2)` (Part D takes `δ' = δ/4`, which asks `σ < δ/2`), and the resulting
bounds for `J` and the budgets. -/

@[expose] public section

namespace ChaosF.Proofs

open RepulsiveChaos RepulsiveChaos.LongEnd MeasureTheory Set
open scoped ENNReal

variable [ProfileFamily]

theorem wk_prefix (D delta sigma B Cocc δ' : ℝ) (hD : 0 < D) (hdelta : 0 < delta)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1/2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc)
    (hd1 : sigma / 2 < δ') :
    ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → TentOccupation p a full Cocc κ →
    κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) → prefixInput p a δ' Cinput := by
  have hlong : LongLevelInput D delta sigma B := long_passage_bound D delta sigma B hD hdelta hsigma hsigma' hB
  obtain ⟨C,A,hCp,_,N₁,h₁⟩ := excursion_budget_of_negative D delta sigma B
    hD hdelta hsigma hsigma' hB hlong
  obtain ⟨N₂,h₂⟩ := log_power_absorb A (δ' - sigma/2) (by linarith)
  obtain ⟨N₃,h₃⟩ := negative_from_tent_occupation Cocc hC
  refine ⟨C,hCp,max (max N₁ N₂) N₃,?_⟩
  intro n p a hp hN ha hT full hfull κ Δ hκ hΔ hocc hsmall s hs _
  have H₁ : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have H₂ : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hneg := h₃ p a ((le_max_right _ _).trans hN) ha full hfull κ Δ hκ hΔ hocc hsmall
  have hN1 : (1 : ℝ) ≤ p.N := by exact_mod_cast (by have := ha.valid.1; omega : 1 ≤ p.N)
  have hN0 : (0 : ℝ) < p.N := zero_lt_one.trans_le hN1
  have hJ : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hL := h₂ p.N H₂
  have hz₁ : RepulsiveChaos.logScale p.N ^ A * (p.N:ℝ) ^ (p.sigma/2) ≤ (p.N:ℝ) ^ δ' := by
    calc
      _ ≤ (p.N:ℝ) ^ (δ' - sigma/2) * (p.N:ℝ) ^ (p.sigma/2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0, hp.2.2.1]; congr 1; ring
  have hz₂ : RepulsiveChaos.logScale p.N ^ A ≤ (p.N:ℝ) ^ δ' :=
    hL.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  refine (h₁ p a hp H₁ ha hT full hfull hneg s hs).trans ?_
  let U := Real.sqrt p.lam * (stressJReal p a s) ^ (3/2:ℝ)
  let V := p.lam * (stressJReal p a s) ^ 2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  calc
    _ = C * ((RepulsiveChaos.logScale p.N ^ A * (p.N:ℝ) ^ (p.sigma/2)) * U + RepulsiveChaos.logScale p.N ^ A * V) := by
      dsimp [U,V]; ring
    _ ≤ C * (((p.N:ℝ) ^ δ') * U + (p.N:ℝ) ^ δ' * V) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hz₁ hU) (mul_le_mul_of_nonneg_right hz₂ hV)) hCp.le
    _ = _ := by dsimp [U,V]; ring

/-- The stress bounds: `J ≤ C k`, the pair budgets, and the prefix input. -/
theorem wk_stress (D delta sigma B Cocc δ' : ℝ) (hD : 0 < D) (hdelta : 0 < delta)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1/2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc)
    (hd1 : sigma / 2 < δ') (hd2 : δ' < delta / 2) :
    ∃ Cinput C : ℝ, 0 < Cinput ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → TentOccupation p a full Cocc κ →
    κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
    prefixInput p a δ' Cinput ∧ ∀ s ∈ Icc 0 p.T,
      stressJ p a s < ⊤ ∧ 0 ≤ stressJReal p a s ∧ stressJReal p a s ≤ C * p.k ∧
      budgetB p a s ≤ C * RepulsiveChaos.logScale p.N * (p.k:ℝ) ^ 2 ∧
      budgetW p a s ≤ C * RepulsiveChaos.logScale p.N * p.lam * (p.k:ℝ) ^ 2 := by
  obtain ⟨Ci,hCi,N₁,h₁⟩ := wk_prefix D delta sigma B Cocc δ' hD hdelta hsigma hsigma' hB hC hd1
  have hs1 : sigma < 1 := by linarith
  obtain ⟨C₀,hC₀,N₂,h₂⟩ := stress_continuation D delta sigma B δ' Ci hdelta hD hsigma hs1 hB
    (by linarith) hd2 hCi
  obtain ⟨Cb,hCb,N₃,h₃⟩ := stress_three_budgets D delta sigma B hdelta hD hsigma hs1 hB
  obtain ⟨Ca,hCa,N₄,h₄⟩ := stress_action_bound D delta sigma B hdelta hD hsigma hs1 hB
  refine ⟨Ci, 2*C₀ + Cb*(2*C₀)^2, hCi, by positivity, max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro n p a hp hN ha hT full hfull κ Δ hκ hΔ hocc hsmall
  have H₁ : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have H₂ : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have H₃ : N₃ ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have H₄ : N₄ ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hpre := h₁ p a hp H₁ ha hT full hfull κ Δ hκ hΔ hocc hsmall
  refine ⟨hpre, fun s hs => ?_⟩
  have hJk := (h₂ p a hp H₂ ha hpre s hs).2
  have hJfin := (h₄ p a hp H₄ ha s hs).2.1
  have hJ0 : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hN1 : 2 ≤ p.N := ha.valid.1
  have hL : 0 ≤ RepulsiveChaos.logScale p.N := by
    unfold RepulsiveChaos.logScale
    refine Real.log_nonneg ?_
    have : (2:ℝ) ≤ p.N := by exact_mod_cast hN1
    linarith
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hsq : (stressJReal p a s) ^ 2 ≤ (2*C₀)^2 * (p.k:ℝ)^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hJ0 hJk 2
  have hCle : Cb*(2*C₀)^2 ≤ 2*C₀ + Cb*(2*C₀)^2 := by linarith
  obtain ⟨hbB, hbW, -⟩ := h₃ p a hp H₃ ha s hs
  refine ⟨hJfin, hJ0, hJk.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hk0), ?_, ?_⟩
  · refine hbB.trans ?_
    calc Cb * RepulsiveChaos.logScale p.N * (stressJReal p a s) ^ 2
        ≤ Cb * RepulsiveChaos.logScale p.N * ((2*C₀)^2 * (p.k:ℝ)^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Cb*(2*C₀)^2) * (RepulsiveChaos.logScale p.N * (p.k:ℝ)^2) := by ring
      _ ≤ (2*C₀ + Cb*(2*C₀)^2) * (RepulsiveChaos.logScale p.N * (p.k:ℝ)^2) := mul_le_mul_of_nonneg_right hCle (by positivity)
      _ = _ := by ring
  · refine hbW.trans ?_
    calc Cb * RepulsiveChaos.logScale p.N * p.lam * (stressJReal p a s) ^ 2
        ≤ Cb * RepulsiveChaos.logScale p.N * p.lam * ((2*C₀)^2 * (p.k:ℝ)^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Cb*(2*C₀)^2) * (RepulsiveChaos.logScale p.N * p.lam * (p.k:ℝ)^2) := by ring
      _ ≤ (2*C₀ + Cb*(2*C₀)^2) * (RepulsiveChaos.logScale p.N * p.lam * (p.k:ℝ)^2) := mul_le_mul_of_nonneg_right hCle (by positivity)
      _ = _ := by ring

end ChaosF.Proofs
