module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.SparseCells

/-! # A dyadic cover of the target speed range -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set Classical

theorem lngC_target_speeds :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∃ S : Finset ℝ,
      (S.card : ℝ) ≤ C * logScale N ∧
      (∀ U ∈ S, (∃ l : ℕ, U = 2 ^ l * (sc xr N / 4)) ∧ U ≤ (N : ℝ) ^ (5 : ℝ)) ∧
      ∀ v ∈ Icc (sc xr N / 4) ((N : ℝ) ^ (5 : ℝ)), ∃ U ∈ S, U / 2 ≤ v ∧ v ≤ 2 * U := by
  let p := (7 - xr) / Real.log 2
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hp : 0 ≤ p := div_nonneg (by norm_num [xr, eta]) h₂.le
  refine ⟨p + 2, by linarith, ?_⟩
  intro N hN
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have hn₁ : (1 : ℝ) ≤ N := by linarith
  have hl := Real.log_nonneg hn₁
  have hlN : Real.log N ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log hn (by linarith)
  let a := sc xr N / 4
  let B := (N : ℝ) ^ (5 : ℝ)
  let m := ⌈p * Real.log N⌉₊
  let w := fun l : ℕ => (2 : ℝ) ^ l * a
  let S := ((Finset.range (m + 1)).image w).filter (fun x => x ≤ B)
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hn _) (by norm_num)

  have hlogratio : Real.log (B / a) ≤ (7 - xr) * Real.log N := by
    dsimp only [a, B, sc]
    rw [Real.log_div (Real.rpow_pos_of_pos hn (5 : ℝ)).ne' (show (N : ℝ) ^ xr / 4 ≠ 0 from ha.ne'), Real.log_rpow hn,
      Real.log_div (Real.rpow_pos_of_pos hn xr).ne' (by norm_num), Real.log_rpow hn]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    have h2N := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN₂
    linarith only [h4, h2N]
  refine ⟨S, ?_, ?_, ?_⟩
  · have hc : S.card ≤ m + 1 :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    have hc' : (S.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hc
    have hm : (m : ℝ) < p * Real.log N + 1 := Nat.ceil_lt_add_one (mul_nonneg hp hl)
    linarith [mul_le_mul_of_nonneg_left hlN hp, st_logScale_one hN]
  · intro U hU
    obtain ⟨hU, hu⟩ := Finset.mem_filter.mp hU
    obtain ⟨l, _, hlU⟩ := Finset.mem_image.mp hU
    exact ⟨⟨l, hlU.symm⟩, hu⟩
  · intro v hv
    obtain ⟨l, hl₁, hl₂⟩ := exists_nat_pow_near ((one_le_div ha).mpr hv.1)
      (by norm_num : (1 : ℝ) < 2)
    have hwv : w l ≤ v := (le_div_iff₀ ha).mp hl₁
    have hwm : w l ≤ B := hwv.trans hv.2
    have hlB : (2 : ℝ) ^ l ≤ B / a := (le_div_iff₀ ha).mpr hwm
    have hlB' := (Real.log_le_log (show 0 < (2 : ℝ) ^ l by positivity) hlB).trans hlogratio
    rw [Real.log_pow] at hlB'
    have hlm : (l : ℝ) ≤ m := by
      refine le_trans ?_ (Nat.le_ceil (p * Real.log N))
      dsimp only [p]
      rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
      exact hlB'
    have hlm' : l ≤ m := by exact_mod_cast hlm
    have hmem : w l ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_le hlm'), rfl⟩, hwm⟩
    have hwp : 0 ≤ w l := by dsimp only [w]; positivity
    refine ⟨w l, hmem, (by linarith : w l / 2 ≤ w l).trans hwv, ?_⟩
    have hvw := (div_lt_iff₀ ha).mp hl₂
    rw [pow_succ] at hvw
    exact (hvw.trans_eq (by dsimp only [w]; ring)).le

end ChaosF.Proofs
