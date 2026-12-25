module

public import ChaosF.Section7.Proofs.MltSBudget
public import ChaosF.Section7.Proofs.MltSCount

/-! # `mlt_mult_sums_test`: the sums for the multiplier (Job MS)

The count part is `mlt_count_array` (MltSCount.lean).  The strong part follows from the count part and the exponent budget
(MltSBudget.lean): a strong edge at a changing triple only restricts the `j` of the count sum, so the strong sum is at most the count sum, which is `≤ Λ₁ N ℓ ρ f G⁴ ≤ N^{-c} p h`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

set_option maxHeartbeats 800000 in
/-- **The sums for the multiplier** (L8353-8412), the statement of `ChaosF.S7.mult_sums_test` (ArrayNodes.lean l.120). -/
theorem mlt_mult_sums_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => MultSums F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  intro Cl ml Ct mt
  obtain ⟨C, _, hC, -, m, N₀, H⟩ := mlt_count_array P hP Bs T pad Cf cf κ a hκ ha Cl ml Ct mt
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (mlt_log_pow_le C hC m)
  refine ⟨C, 1 / 100, hC, by norm_num, m, max (max N₀ N₁) 2, ?_⟩
  intro F N L back hN hSetup hOk
  have hN' : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨G, hG, HG⟩ := H F N L back hN' hSetup hOk
  refine ⟨G, hG, fun Z hZ S₀ hPr hsum => ?_⟩
  obtain ⟨O, hO, hS⟩ := HG Z hZ S₀ hPr hsum
  refine ⟨O, hO, fun S hS' => ?_⟩
  have hcount : mlt_CountP F L back Z (ypos F L back Z) κ (Ct * logScale N ^ mt) (C * logScale N ^ m) S :=
    hS S hS'
  have hΛ : C * logScale N ^ m ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := hN₁ N hN1
  have hlog : 0 ≤ logScale N := Real.log_nonneg (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith)
  have hΛ₀ : 0 ≤ C * logScale N ^ m := mul_nonneg hC.le (pow_nonneg hlog m)
  have hbud := mlt_count_budget N hN2 L hOk.level (C * logScale N ^ m) hΛ₀ hΛ
  have hstrong := mlt_strong_of_count F L back Z (ypos F L back Z) κ (Ct * logScale N ^ mt) (C * logScale N ^ m)
    (1 / 100) S (fun i j => ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ Chg F L back Z (Ct * logScale N ^ mt) i k ∧ ∃ r l,
      (r = i ∨ r = k) ∧ Ne F L back Z S₀ r l ∧
      L.I.pr F.E back (Z r) (Z l) * L.I.pu F.E back (Z r) (Z l) ≤ Ct * logScale N ^ mt * (scDl N * scRf N * gg N) ∧
      (r = i → l = j → scRdir N ≤ L.I.pr F.E back (Z i) (Z j)) ∧
      (r = i → l ≠ j → scRf N ≤ L.I.pr F.E back (Z i) (Z l)) ∧
      (r = k → l = j → scRf N ≤ L.I.pr F.E back (Z k) (Z j)))
    (fun i j hij => by
      obtain ⟨k, hkS, hki, hkj, hk, -⟩ := hij
      exact ⟨k, hkS, hki, hkj, hk⟩) hcount hbud
  refine ⟨hcount, ?_⟩
  convert hstrong using 12

end ChaosF.Proofs
