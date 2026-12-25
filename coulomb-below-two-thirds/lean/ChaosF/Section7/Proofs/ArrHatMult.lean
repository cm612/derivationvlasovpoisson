module

public import ChaosF.Section7.Proofs.MltSBudget
public import ChaosF.Section7.Proofs.ArrHatAssembly
public import ChaosF.Section7.Proofs.ArrHatMltCount

/-! # Multiplier sums on the translated array -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

private theorem arr_hat_mult_of_count (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ)
    (hc : arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ Λ₁ _ _ S => mlt_CountP F L false Z y κ Λ Λ₁ S) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ Λ₁ c S₀ S => MultSums F L false Z y κ Λ Λ₁ c S₀ S := by
  intro Cl ml Ct mt
  obtain ⟨C, _, hC, -, m, N₀, H⟩ := hc Cl ml Ct mt
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (mlt_log_pow_le C hC m)
  refine ⟨C, 1 / 100, hC, by norm_num, m, max (max N₀ N₁) 2, ?_⟩
  intro F N L hN hSetup hOk
  have hN' : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  refine arr_hat_mono (H F N L hN' hSetup hOk) ?_
  intro Zh ξ hgood
  dsimp only
  intro S₀ hPr hsum
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨O, hO, hS⟩ := hgood S₀ hPr hsum
  refine ⟨O, hO, fun S hS' => ?_⟩
  have hcount : mlt_CountP F L false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m) S :=
    hS S hS'
  have hΛ : C * logScale N ^ m ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := hN₁ N hN1
  have hlog : 0 ≤ logScale N := Real.log_nonneg (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith)
  have hΛ₀ : 0 ≤ C * logScale N ^ m := mul_nonneg hC.le (pow_nonneg hlog m)
  have hbud := mlt_count_budget N hN2 L hOk.1.level (C * logScale N ^ m) hΛ₀ hΛ
  have hstrong := mlt_strong_of_count F L false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m)
    (1 / 100) S (fun i j => ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ Chg F L false Z (Ct * logScale N ^ mt) i k ∧ ∃ r l,
      (r = i ∨ r = k) ∧ Ne F L false Z S₀ r l ∧
      L.I.pr F.E false (Z r) (Z l) * L.I.pu F.E false (Z r) (Z l) ≤ Ct * logScale N ^ mt * (scDl N * scRf N * gg N) ∧
      (r = i → l = j → scRdir N ≤ L.I.pr F.E false (Z i) (Z j)) ∧
      (r = i → l ≠ j → scRf N ≤ L.I.pr F.E false (Z i) (Z l)) ∧
      (r = k → l = j → scRf N ≤ L.I.pr F.E false (Z k) (Z j)))
    (fun i j hij => by
      obtain ⟨k, hkS, hki, hkj, hk, -⟩ := hij
      exact ⟨k, hkS, hki, hkj, hk⟩) hcount hbud
  refine ⟨hcount, ?_⟩
  convert hstrong using 12

/-- The translated changing-factor count and its strong restriction. -/
theorem arr_hat_mult (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hClass : arr_hat_Class P Bs T pad Cf cf κ χ) (hAdj : arr_hat_Adj P Bs T pad Cf cf κ χ) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ Λ₁ c S₀ S => MultSums F L false Z y κ Λ Λ₁ c S₀ S :=
  arr_hat_mult_of_count P Bs T pad Cf cf κ a χ
    (arr_hat_assemble hP ha (arr_hat_mlt_count P hP Bs T pad Cf cf κ a χ hκ ha hClass hAdj))

end ChaosF.Proofs
