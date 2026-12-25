module

public import ChaosF.Section9.Proofs.LngCScales
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # A common mass scale for the final list across all speeds (L10620–10670) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9 Set

/-- Leave two units of η in the catalogue bound. -/
noncomputable def lngC_M : ℝ := 261 / 1000 + xD - 2 * eta

theorem lngC_target_slab :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ U : ℝ, sc xr N / 4 ≤ U →
      ∃ z ∈ Icc (1 / 100 : ℝ) (261 / 1000 + xD),
        min 1 U = sc (z - lngC_M) N ∧ z ≤ lngC_M ∧
        sc z N / min 1 U = sc lngC_M N ∧
        lngC_slabLen N z U * U = sc (xT - lngC_M) N := by
  obtain ⟨N₀,h₀⟩ := lp_absorb 4 (1 / 1000) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hn hN U hU
  have hn₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn₀ := zero_lt_one.trans hn₁
  have hpos : 0 < U := (div_pos (Real.rpow_pos_of_pos hn₀ _) (by norm_num : (0 : ℝ) < 4)).trans_le hU
  have hp : 0 < min 1 U := lt_min one_pos hpos
  let u := Real.logb N (min 1 U)
  have hu : min 1 U = sc u N := (Real.rpow_logb hn₀ hn₁.ne' hp).symm
  have hu₁ : u ≤ 0 := (Real.logb_le_iff_le_rpow hn₁ hp).mpr (by
    rw [Real.rpow_zero]; exact min_le_left _ _)
  have hu₀ : xr - 1 / 1000 ≤ u := by
    apply (Real.le_logb_iff_rpow_le hn₁ hp).mpr
    refine le_min (Real.rpow_le_one_of_one_le_of_nonpos hn₁.le (by norm_num [xr, eta])) ?_
    apply le_trans _ hU
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (mul_le_mul_of_nonneg_left (h₀ N hn) (Real.rpow_nonneg hn₀.le _)).trans
    rw [← Real.rpow_add hn₀, sub_add_cancel]
    exact le_rfl
  refine ⟨lngC_M + u, ⟨?_, ?_⟩, by rw [add_sub_cancel_left]; exact hu,
    by linarith, ?_, ?_⟩
  · unfold lngC_M xD eta
    unfold xr eta at hu₀
    linarith
  · unfold lngC_M eta
    linarith
  · rw [hu]
    unfold sc
    rw [← Real.rpow_sub hn₀, add_sub_cancel_right]
  · have hmm : U / max 1 U = min 1 U := by
      rcases le_total 1 U with h | h
      · rw [max_eq_right h, min_eq_left h, div_self hpos.ne']
      · rw [max_eq_left h, min_eq_right h, div_one]
    unfold lngC_slabLen
    rw [div_mul_eq_mul_div, mul_div_assoc, hmm, hu]
    unfold sc
    rw [← Real.rpow_add hn₀]
    congr 1
    ring

end ChaosF.Proofs
