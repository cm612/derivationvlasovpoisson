module

public import ChaosF.Section9.Proofs.LngCTargetFirstSlab
public import ChaosF.Section7.Proofs.PthScales

/-! # The slab length at the dagger level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9 Set

theorem lngC_late_slab :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ U : ℝ, sc (xVd) N / 4 ≤ U →
      ∃ z ∈ Icc (1 / 1000 : ℝ) (261 / 1000 + xD),
        min 1 U = sc (z - lngC_M1 xDd) N ∧ z ≤ lngC_M1 xDd ∧
        sc z N / min 1 U = sc (lngC_M1 xDd) N ∧
        lngC_slabLen N z U * U = sc (xT - lngC_M1 xDd) N ∧
        logScale N ^ 4 * sc eW N ≤ U := by
  obtain ⟨N₀,h₀⟩ := lp_absorb 4 (1 / 1000) (by norm_num)
  obtain ⟨N₁,h₁⟩ := pth_log_small 4 (1 / 1000) 4 (by norm_num)
  refine ⟨N₀ + N₁, ?_⟩
  intro N hn hN U hU
  have hends : 1 / 1000 + 1 / 1000 ≤ lngC_M1 xDd + xVd ∧ xVd ≤ 0 ∧
      eW + 1 / 1000 ≤ xVd := by
    norm_num [lngC_M1,xDd,xVd,eW,eta]
  have hn₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn₀ := zero_lt_one.trans hn₁
  have hpos : 0 < U := (div_pos (Real.rpow_pos_of_pos hn₀ _) (by norm_num : (0 : ℝ) < 4)).trans_le hU
  have hp : 0 < min 1 U := lt_min one_pos hpos
  let u := Real.logb N (min 1 U)
  have hu : min 1 U = sc u N := (Real.rpow_logb hn₀ hn₁.ne' hp).symm
  have hu₁ : u ≤ 0 := (Real.logb_le_iff_le_rpow hn₁ hp).mpr (by
    rw [Real.rpow_zero]; exact min_le_left _ _)
  have hu₀ : xVd - 1 / 1000 ≤ u := by
    apply (Real.le_logb_iff_rpow_le hn₁ hp).mpr
    refine le_min (Real.rpow_le_one_of_one_le_of_nonpos hn₁.le (by linarith [hends.2.1])) ?_
    apply le_trans _ hU
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (mul_le_mul_of_nonneg_left (h₀ N (by omega)) (Real.rpow_nonneg hn₀.le _)).trans
    rw [← Real.rpow_add hn₀, sub_add_cancel]
    exact le_rfl
  refine ⟨lngC_M1 xDd + u, ⟨?_, ?_⟩, by rw [add_sub_cancel_left]; exact hu,
    by linarith, ?_, ?_, ?_⟩
  · linarith [hends.1]
  · unfold lngC_M1
    norm_num [xDd,xD,eta]; linarith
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

  · have hlog := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (1 / 1000 : ℝ))).mp (h₁ N (by omega))
    have hb : 4 * logScale N ^ 4 ≤ sc (1 / 1000) N := by
      unfold sc
      exact hlog.trans (by linarith [Real.rpow_nonneg hn₀.le (1 / 1000 : ℝ)])
    refine ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ?_).trans hU
    calc
      _ = (4 * logScale N ^ 4) * sc eW N := by ring
      _ ≤ sc (1 / 1000) N * sc eW N :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hn₀.le _)
      _ = sc (1 / 1000 + eW) N := (Real.rpow_add hn₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁.le (by linarith [hends.2.2])

end ChaosF.Proofs
