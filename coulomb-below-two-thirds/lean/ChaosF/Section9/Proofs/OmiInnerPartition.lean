module

public import ChaosF.Section9.Proofs.OmiInnerSum

/-! # Summing a uniform error over the truncated partition -/

@[expose] public section

namespace ChaosF.Proofs

theorem omi_inner_partition {b t T C : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htT : t ≤ T)
    (hC : 0 ≤ C) (f w : ℕ → ℝ)
    (herr : ∀ l < nSteps b t, 0 ≤ startOf b l → startOf b l ≤ endOf b t l →
      endOf b t l ≤ T → |f l - w l| ≤ C * (endOf b t l - startOf b l)) :
    |∑ l ∈ Finset.range (nSteps b t), f l| ≤
      |∑ l ∈ Finset.range (nSteps b t), w l| + T * C := by
  let F (j : ℕ) := min ((j : ℝ) * b) t
  have h0 : F 0 = 0 := by simp [F, min_eq_left ht]
  have hdiff : |∑ l ∈ Finset.range (nSteps b t), (f l - w l)| ≤ T * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l ∈ Finset.range (nSteps b t), C * (F (l+1) - F l) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have h := Finset.mem_range.mp hl
        have hl₀ : (l : ℝ) * b < t := (lt_div_iff₀ hb).mp (Nat.lt_ceil.mp h)
        have hl₁ : startOf b l ≤ endOf b t l :=
          le_min (mul_le_mul_of_nonneg_right (by simp) hb.le) hl₀.le
        rw [show F l = startOf b l from min_eq_left hl₀.le,
          show F (l+1) = endOf b t l by simp [F,endOf]]
        exact herr l h (by unfold startOf; positivity) hl₁ ((min_le_right _ _).trans htT)
      _ ≤ T * C := by
        rw [← Finset.mul_sum, Finset.sum_range_sub, h0, sub_zero, mul_comm T]
        exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans htT) hC
  rw [Finset.sum_sub_distrib] at hdiff
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hdiff)

theorem omi_inner_grouped {b t T L B : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htT : t ≤ T)
    (hL : 0 < L) (hL₁ : L ≤ 1) (hB : 0 ≤ B) (w : ℕ → ℝ)
    (hw : ∀ g : ℕ, |∑ l ∈ (Finset.range (nSteps b t)).filter
      (fun l => l / ⌈L / b⌉₊ = g), w l| ≤ B * L) :
    |∑ l ∈ Finset.range (nSteps b t), w l| ≤ (T + 1) * B := by
  refine (omi_inner_sum L b t (B * L) hL hb ht (mul_nonneg hB hL.le)
    _ ((div_le_iff₀ hb).mp (Nat.le_ceil _)) w hw).trans ?_
  calc
    _ = (t + L) * B := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add htT hL₁) hB

end ChaosF.Proofs
