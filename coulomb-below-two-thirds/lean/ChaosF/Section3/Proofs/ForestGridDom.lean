module

public import ChaosF.Section3.Proofs.ForestGrid

/-! # Domination of forest tubes by the grid (`fo_test`, `fo_dom`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

lemma fo_sc_le_exp {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := by
  unfold sc; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

lemma fo_sc_pos' {N : ℕ} (hN : 0 < N) (a : ℝ) : 0 < sc a N := by
  unfold sc; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) a

lemma fo_sc_le_one {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ≤ 0) : sc a N ≤ 1 := by
  unfold sc; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) ha

lemma fo_sc_mul' {N : ℕ} (hN : 0 < N) (a b : ℝ) : sc a N * sc b N = sc (a + b) N := by
  unfold sc; rw [Real.rpow_add (by exact_mod_cast hN)]

lemma fo_sc_div' {N : ℕ} (hN : 0 < N) (a b : ℝ) : sc a N / sc b N = sc (a - b) N := by
  unfold sc; rw [Real.rpow_sub (by exact_mod_cast hN)]

lemma fo_rpow_ge (A δ : ℝ) (hδ : 0 < δ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → A ≤ (N : ℝ) ^ δ := by
  refine ⟨⌈(max A 1) ^ (1 / δ)⌉₊, fun N hN => ?_⟩
  have hpos : 0 ≤ max A 1 := zero_le_one.trans (le_max_right _ _)
  have hx : (max A 1) ^ (1 / δ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hA : max A 1 = ((max A 1) ^ (1 / δ)) ^ δ := by
    rw [← Real.rpow_mul hpos, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) hx hδ.le
  calc A ≤ max A 1 := le_max_left _ _
    _ = ((max A 1) ^ (1 / δ)) ^ δ := hA
    _ ≤ (N : ℝ) ^ δ := hm

lemma fo_thr (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ 4 * (K + 1) ≤ (N : ℝ) ^ ((3 : ℝ) / 50) ∧
    3 ≤ (N : ℝ) ^ ((17 : ℝ) / 100) := by
  obtain ⟨N₁, h1⟩ := fo_rpow_ge (4 * (K + 1)) (3 / 50) (by norm_num)
  obtain ⟨N₂, h2⟩ := fo_rpow_ge 3 (17 / 100) (by norm_num)
  exact ⟨N₁ + N₂ + 2, fun N hN => ⟨by omega, h1 N (by omega), h2 N (by omega)⟩⟩

lemma fo_eH_three (N : ℕ) (hN : 1 ≤ N) (h3 : 3 ≤ (N : ℝ) ^ ((17 : ℝ) / 100)) : 3 * sc eH N ≤ 1 := by
  have hN0 : 0 < N := by omega
  have hA : 0 ≤ sc eH N := (fo_sc_pos' hN0 eH).le
  have hp : sc eH N * sc (17 / 100) N ≤ 1 := by
    rw [mul_comm, fo_sc_mul' hN0]
    exact fo_sc_le_one hN (by unfold eH eta; norm_num)
  have h3' : 3 ≤ sc (17 / 100) N := h3
  nlinarith [mul_le_mul_of_nonneg_right h3' hA]

lemma fo_eH_le : eH ≤ -(17 / 100) := by unfold eH eta; norm_num

lemma fo_t_bounds (g : ℝ) (hg : g ∈ Icc cStar EStar) :
    0 ≤ (g - cStar) / (EStar - cStar) ∧ (g - cStar) / (EStar - cStar) ≤ 1 := by
  obtain ⟨hg1, hg2⟩ := hg
  unfold cStar EStar at *
  constructor
  · exact div_nonneg (by linarith) (by norm_num)
  · rw [div_le_one (by norm_num)]
    linarith

lemma fo_T2_bounds (g : ℝ) (hg : g ∈ Icc cStar EStar) : 0 ≤ T2 g ∧ T2 g ≤ 3 := by
  have ht := fo_t_bounds g hg
  unfold T2 affineLevel
  obtain ⟨h0, h1⟩ := ht
  generalize (g - cStar) / (EStar - cStar) = t at h0 h1 ⊢
  constructor <;> norm_num <;> linarith

lemma fo_theta_le (N : ℕ) (hN : 1 ≤ N) (g : ℝ) (hg : g ∈ Icc cStar EStar) :
    theta2 N g ≤ sc eH N := by
  have hT := fo_T2_bounds g hg
  have hp : 0 ≤ T2 g * eP := mul_nonneg hT.1 (by unfold eP eta; norm_num)
  unfold theta2
  apply fo_sc_le_exp hN
  linarith

end ChaosF.Proofs
