module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.SparseCells

/-! # The number of dyadic levels on a long interval -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set Classical

theorem lngC_push_levels :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∃ S : Finset ℝ,
      (∀ x, x ∈ S ↔ IsLvl N x) ∧ (S.card : ℝ) ≤ C * logScale N := by
  let p := (xD - xe) / Real.log 2
  have he : xe ≤ xD := by norm_num [xe, xD, eta]
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr he) hlog₂.le
  refine ⟨p + 4, by linarith, ?_⟩
  intro N hN
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hlog := Real.log_pos (show (1 : ℝ) < N by linarith)
  let m := ⌈p * Real.log N⌉₊
  let v := fun l : ℕ => xD - l * Real.log 2 / Real.log N
  let B := (Finset.range (m + 1)).image v
  let S := (insert xe (insert xD B)).filter (IsLvl N)
  refine ⟨S, ?_, ?_⟩
  · intro x
    refine ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨?_, hx⟩⟩
    obtain ⟨hxRange, hxe | hxD | ⟨l, hdyadic⟩⟩ := hx
    · exact Finset.mem_insert.mpr (Or.inl hxe)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hxD)))
    · have hl : (xD - x) * Real.log N = (l : ℝ) * Real.log 2 := by
        have h := congrArg Real.log hdyadic
        simpa only [sc, Real.log_rpow hNp, Real.log_pow] using h
      have hlm : (l : ℝ) ≤ p * Real.log N := by
        dsimp only [p]
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hlog₂).mpr
        rw [← hl]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left hxRange.1 _) hlog.le
      have hlm' : l ≤ m := by exact_mod_cast hlm.trans (Nat.le_ceil _)
      have hv : v l = x := by
        dsimp only [v]
        rw [← hl, mul_div_cancel_right₀ _ hlog.ne']
        ring
      have hB : x ∈ B := Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_le hlm'), hv⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB)
  · have hcard : S.card ≤ m + 1 + 1 + 1 := by
      calc
        _ ≤ (insert xe (insert xD B)).card := Finset.card_filter_le _ _
        _ ≤ (insert xD B).card + 1 := Finset.card_insert_le _ _
        _ ≤ B.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ ≤ _ := by
          have hB : B.card ≤ m + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
          omega
    have hcard' : (S.card : ℝ) ≤ (m : ℝ) + 1 + 1 + 1 := by exact_mod_cast hcard
    have hceil : (m : ℝ) < p * Real.log N + 1 := Nat.ceil_lt_add_one (mul_nonneg hp hlog.le)
    have hlogN : Real.log N ≤ logScale N := by
      unfold logScale RepulsiveChaos.logScale
      exact Real.log_le_log hNp (by linarith)
    linarith [mul_le_mul_of_nonneg_left hlogN hp, st_logScale_one hN]

end ChaosF.Proofs
