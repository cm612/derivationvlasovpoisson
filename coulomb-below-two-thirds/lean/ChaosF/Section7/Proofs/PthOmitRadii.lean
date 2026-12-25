module

public import ChaosF.Section3.Proofs.SparseCells
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # A logarithmic family of radii for omission tests -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

private theorem pth_omit_radius_cover (a y : ℝ) (ha : 0 < a) (hay : a ≤ y) (hy : y ≤ 1) :
    ∃ m ≤ ⌈Real.logb 2 (1 / a)⌉₊, y ≤ a * (2 : ℝ) ^ m ∧ a * (2 : ℝ) ^ m ≤ 2 * y := by
  have hp := div_pos (ha.trans_le hay) ha
  let l := Real.logb 2 (y / a)
  let m := ⌈l⌉₊
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) ((one_le_div ha).mpr hay)
  have hm : m ≤ ⌈Real.logb 2 (1 / a)⌉₊ := Nat.ceil_mono
    (Real.logb_le_logb_of_le (by norm_num) hp (div_le_div_of_nonneg_right hy ha.le))
  have hlo : y / a ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hp).mp (Nat.le_ceil l)
  have hhi : (2 : ℝ) ^ m ≤ (y / a) * 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.ceil_lt_add_one hl).le
    rwa [Real.rpow_natCast, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      show (2 : ℝ) ^ l = y / a from Real.rpow_logb (by norm_num) (by norm_num) hp] at h
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [mul_comm a] using (div_le_iff₀ ha).mp hlo
  · exact (mul_le_mul_of_nonneg_left hhi ha.le).trans_eq (by field_simp)

theorem pth_omit_radii {N : ℕ} (hN : 2 ≤ N) :
    ∃ R : Finset ℝ, (R.card : ℝ) ≤ 8 * logScale N ∧
      (∀ r ∈ R, scRf N ≤ r ∧ r ≤ 2) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ r ∈ R, x ≤ r ∧ r ≤ 2 * max (scRf N) x := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlogN : Real.log (N : ℝ) ≤ logScale N := by
    apply Real.log_le_log hp
    linarith
  have hlog₁ := st_logScale_one hN
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  let a := scRf N
  let l := Real.logb 2 (1 / a)
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have ha₁ : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by norm_num [scRf, powScale, eta])
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) ((one_le_div ha).mpr ha₁)
  have hlu : l ≤ 2 * logScale N := by
    unfold l Real.logb a scRf powScale
    rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos hp _).ne', Real.log_one,
      Real.log_rpow hp, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    have hh := mul_le_mul_of_nonneg_left hlog₂ (show 0 ≤ 2 * logScale N by linarith)
    norm_num [eta] at *
    linarith
  let Q := (Finset.range (⌈l⌉₊ + 1)).image fun m => a * (2 : ℝ) ^ m
  let R := Q.filter fun r => r ≤ 2
  refine ⟨R, ?_, ?_, ?_⟩
  · have hcard : R.card ≤ ⌈l⌉₊ + 1 :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    have hc : (R.card : ℝ) ≤ (⌈l⌉₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith [Nat.ceil_lt_add_one hl]
  · intro r hr
    obtain ⟨hm, hru⟩ := Finset.mem_filter.mp hr
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num)), hru⟩
  · intro x _ hx
    let y := max a x
    have hy : y ≤ 1 := max_le ha₁ hx
    obtain ⟨m, hm, hlo, hhi⟩ := pth_omit_radius_cover a y ha (le_max_left _ _) hy
    refine ⟨a * (2 : ℝ) ^ m, ?_, (le_max_right a x).trans hlo, hhi⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩, by linarith⟩

end ChaosF.Proofs
