module

public import ChaosF.Section3.Proofs.SparseCells

/-! # Absorbing the coefficients in the suffix comparison -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_compare_gain (C : ℝ) (m : ℕ) (hC : 0 < C) {N : ℕ} (hN : 2 ≤ N) :
    let A := C * logScale N ^ m
    let H := 200 * (C + 1) ^ 2 * logScale N ^ (2 * m + 1)
    1 ≤ H ∧ A ≤ H ∧ ∀ B P t : ℝ, H ≤ B → 0 ≤ P → 0 ≤ t →
      2 * (8 * (B * (P + t))) + (2 * (B * (P + t)) + 2 * (B * (P + t)) +
        A * ((8 * logScale N) * (2 * ((5 + 2 * A) * t)))) ≤ H * B * (P + t) := by
  intro A H
  let L := logScale N
  let S := (A + 1) ^ 2 * L
  have hL : 1 ≤ L := st_logScale_one hN
  have hL₀ := zero_le_one.trans hL
  have hLm : 1 ≤ L ^ m := one_le_pow₀ hL
  have hA : 0 ≤ A := mul_nonneg hC.le (pow_nonneg hL₀ _)
  have hSq : 1 ≤ (A + 1) ^ 2 := by nlinarith [sq_nonneg A]
  have hS : 1 ≤ S := hSq.trans (le_mul_of_one_le_right (sq_nonneg _) hL)
  have hAS : A ≤ S :=
    (show A ≤ (A + 1) ^ 2 by nlinarith [sq_nonneg A]).trans
      (le_mul_of_one_le_right (sq_nonneg _) hL)
  have hSH : 200 * S ≤ H := by
    have hbase : A + 1 ≤ (C + 1) * L ^ m := by
      change C * L ^ m + 1 ≤ _
      rw [add_mul, one_mul]
      exact add_le_add le_rfl hLm
    have hpow := pow_le_pow_left₀ (show 0 ≤ A + 1 by linarith) hbase 2
    calc
      _ ≤ 200 * (((C + 1) * L ^ m) ^ 2 * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hL₀) (by norm_num)
      _ = H := by
        change _ = 200 * (C + 1) ^ 2 * L ^ (2 * m + 1)
        rw [pow_succ L (2 * m), Nat.mul_comm 2 m, pow_mul L m 2, mul_pow]
        ring
  have hH : 1 ≤ H := (show 1 ≤ 200 * S by linarith).trans hSH
  refine ⟨hH, hAS.trans ((show S ≤ 200 * S by linarith).trans hSH), ?_⟩
  intro B P t hB hP ht
  have hPt : 0 ≤ P + t := add_nonneg hP ht
  have htB : t ≤ B * (P + t) :=
    (show t ≤ P + t by linarith).trans (le_mul_of_one_le_left hPt (hH.trans hB))
  have hc : 16 * A * L * (5 + 2 * A) ≤ 80 * S := by
    change 16 * A * L * (5 + 2 * A) ≤ 80 * ((A + 1) ^ 2 * L)
    calc
      _ = (16 * A * (5 + 2 * A)) * L := by ring
      _ ≤ (80 * (A + 1) ^ 2) * L :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A]) hL₀
      _ = _ := by ring
  calc
    _ = 20 * (B * (P + t)) + (16 * A * L * (5 + 2 * A)) * t := by
      unfold L
      ring
    _ ≤ 20 * (B * (P + t)) + (80 * S) * (B * (P + t)) :=
      add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc ht).trans
        (mul_le_mul_of_nonneg_left htB (by linarith)))
    _ = (20 + 80 * S) * (B * (P + t)) := by ring
    _ ≤ H * (B * (P + t)) :=
      mul_le_mul_of_nonneg_right ((show 20 + 80 * S ≤ 200 * S by linarith).trans hSH)
        (mul_nonneg (zero_le_one.trans (hH.trans hB)) hPt)
    _ = _ := by ring

end ChaosF.Proofs
