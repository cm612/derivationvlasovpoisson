module

public import ChaosF.Section9.LongDefs

/-! # Cost of the final lists used to build the forest -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9

private lemma lngC_push_pos {N : ℕ} {P : Pm} {D : Block N} {τ : VisitTest}
    (hN : 2 ≤ N) (h : LOk P D τ) : 0 < τ.B ∧ 0 < τ.U ∧ 0 < τ.len := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmin := Real.rpow_pos_of_pos hp (-(P.m : ℝ))
  have hB := hmin.trans_le (h.poly τ.B (by simp)).1
  have hU := hmin.trans_le (h.poly τ.U (by simp)).1
  exact ⟨hB, hU, (div_pos hB hU).trans_le h.mesh⟩

theorem lngC_push_nonneg {N : ℕ} {P : Pm} {D : Block N} {τ : VisitTest}
    (hN : 2 ≤ N) (h : LOk P D τ) : 0 ≤ τ.mean ∧ 0 ≤ cost τ := by
  obtain ⟨_, hU, hlen⟩ := lngC_push_pos hN h
  unfold VisitTest.mean cost
  constructor <;> positivity

theorem lngC_push_cost {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (x : ℝ)
    (L : Finset VisitTest) (hL : FinalList P D (sc xD N) x L) :
    (∑ τ ∈ L, τ.mean) ≤ (∑ τ ∈ L, cost τ) ∧
    (∑ τ ∈ L, cost τ) ≤ (P.Lv N * sc (xT + x) N) ^ 2 *
      (P.Lv N * (D.k * (sc xT N * (charge N / D.ε) / sc xD N))) := by
  constructor
  · refine Finset.sum_le_sum fun τ hτ => ?_
    have hcost := (lngC_push_nonneg hN (hL.ok τ hτ).1).2
    calc
      τ.mean = cost τ * min 1 (τ.U ^ 3) := by unfold VisitTest.mean cost; ring
      _ ≤ cost τ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hcost
      _ = cost τ := mul_one _
  · let b := P.Lv N * sc (xT + x) N
    calc
      _ ≤ ∑ τ ∈ L, b ^ 2 * (τ.len * τ.U) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        obtain ⟨hB, hU, hlen⟩ := lngC_push_pos hN (hL.ok τ hτ).1
        have hb : τ.B ≤ b := (hL.ok τ hτ).2.1
        rw [cost, mul_comm (τ.len * τ.U)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hb 2) (mul_nonneg hlen.le hU.le)
      _ = b ^ 2 * ∑ τ ∈ L, τ.len * τ.U := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hD : sc xD N ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
        exact mul_le_mul_of_nonneg_left (by simpa only [div_self hD, mul_one] using hL.mass)
          (sq_nonneg b)

end ChaosF.Proofs
