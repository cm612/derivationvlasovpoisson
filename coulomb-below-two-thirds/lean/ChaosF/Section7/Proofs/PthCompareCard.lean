module

public import ChaosF.Section7.Proofs.PthWorkShell
public import ChaosF.Section3.Proofs.SparseCells

@[expose] public section

namespace ChaosF.Proofs
open ChaosF.S7

/-- The dyadic shell family has at most `8 * log (2 * N)` members. -/
theorem pth_compare_card {N : ℕ} (F : S6.Pred) (hN : 2 ≤ N) (hβ : BetaRange F.E.β) :
    ((shells F.E N).card : ℝ) ≤ 8 * logScale N := by
  let x := Real.logb 2 (scRho N / F.E.ε N)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlogN' : Real.log (N : ℝ) ≤ logScale N := by
    apply Real.log_le_log hp
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : x = (F.E.β - 565751 * eta) * Real.log (N : ℝ) / Real.log 2 := by
    unfold x Real.logb scRho powScale Env.ε coreRadius
    rw [Real.log_div (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hp _).ne',
      Real.log_rpow hp, Real.log_rpow hp]
    push_cast
    ring
  have hx₀ : 0 ≤ x := by
    rw [hx]
    exact div_nonneg (mul_nonneg (by linarith [hβ.1, show eta = 1 / 1000000 from rfl]) hlogN)
      (by linarith)
  have hx' : x ≤ 2 * logScale N := by
    rw [hx, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    calc
      _ ≤ 1 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right
        (by linarith [hβ.2, show eta = 1 / 1000000 from rfl]) hlogN
      _ = Real.log (N : ℝ) := one_mul _
      _ ≤ logScale N := hlogN'
      _ = (2 * logScale N) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog2 (by linarith [st_logScale_one hN])
  have hcard : (shells F.E N).card ≤ ⌈x⌉₊ + 1 := by
    calc
      _ ≤ (Finset.range (⌈x⌉₊ + 1)).card :=
        Finset.card_image_le (s := Finset.range (⌈x⌉₊ + 1))
          (f := fun j => max (F.E.ε N) (scRho N / (2 : ℝ) ^ j))
      _ = _ := Finset.card_range _
  have hc : ((shells F.E N).card : ℝ) ≤ (⌈x⌉₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith [Nat.ceil_lt_add_one hx₀, st_logScale_one hN]

end ChaosF.Proofs
