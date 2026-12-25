module

public import ChaosF.Section4.FrameDefs

/-! # Summing the short-block contributions by long-block index -/

@[expose] public section

namespace ChaosF.Proofs

theorem omi_inner_sum (L b t B : ℝ) (hL : 0 < L) (hb : 0 < b) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (k : ℕ) (hk : L ≤ (k : ℝ) * b) (w : ℕ → ℝ)
    (hw : ∀ g : ℕ, |∑ l ∈ (Finset.range (nSteps b t)).filter (fun l => l / k = g), w l| ≤ B) :
    |∑ l ∈ Finset.range (nSteps b t), w l| ≤ (t / L + 1) * B := by
  have hmap : ∀ l ∈ Finset.range (nSteps b t), l / k ∈ Finset.range (nSteps L t) := by
    intro l hl
    have hshort : (l : ℝ) * b < t :=
      (lt_div_iff₀ hb).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hl))
    have hmul : (↑(l / k : ℕ) : ℝ) * k ≤ l := by exact_mod_cast Nat.div_mul_le_self l k
    have hlong : (↑(l / k : ℕ) : ℝ) * L < t := by
      calc
        _ ≤ (↑(l / k : ℕ) : ℝ) * ((k : ℝ) * b) :=
          mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
        _ = ((↑(l / k : ℕ) : ℝ) * k) * b := by ring
        _ ≤ (l : ℝ) * b := mul_le_mul_of_nonneg_right hmul hb.le
        _ < t := hshort
    exact Finset.mem_range.mpr (Nat.lt_ceil.mpr ((lt_div_iff₀ hL).mpr hlong))
  rw [← Finset.sum_fiberwise_of_maps_to hmap w]
  calc
    _ ≤ ∑ g ∈ Finset.range (nSteps L t),
        |∑ l ∈ (Finset.range (nSteps b t)).filter (fun l => l / k = g), w l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Finset.range (nSteps L t), B := Finset.sum_le_sum fun g _ => hw g
    _ = (nSteps L t : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hL.le)).le hB

end ChaosF.Proofs
