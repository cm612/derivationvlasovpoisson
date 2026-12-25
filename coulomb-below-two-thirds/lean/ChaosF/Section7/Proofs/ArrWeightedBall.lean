module

public import ChaosF.Section7.Proofs.ArrWeightedShell
public import ChaosF.Section6.Proofs.MatchingBudget

@[expose] public section

namespace ChaosF.Proofs

/-- A cubic local weight bound and a total weight bound control the full inverse-square sum. -/
theorem arr_weighted_ball {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) {W B d : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (hd : 0 < d)
    (hd1 : d ≤ 1) (ht : ∑ i, w i ≤ W)
    (h : ∀ y ≥ d, ∑ i ∈ Finset.univ.filter (fun i => x i ≤ y), w i ≤ W * y ^ 3 + B) :
    ∑ i, w i / (d + x i) ^ 2 ≤ 33 * (W + B / d ^ 2) := by
  obtain ⟨k, hk₁, hk₂⟩ := S6.matching_dyadic (1 / d)
    ((le_div_iff₀ hd).mpr (by simpa only [one_mul] using hd1))
  let r := (2 : ℝ) ^ k * d
  have hr₁ : 1 ≤ r := (div_le_iff₀ hd).mp hk₁
  have hr₂ : r ≤ 2 := by
    have hp := mul_le_mul_of_nonneg_right hk₂ hd.le
    rw [mul_assoc, div_mul_cancel₀ _ hd.ne', mul_one] at hp
    exact hp
  let S := Finset.univ.filter (fun i => x i ≤ r)
  let f := fun i => w i / (d + x i) ^ 2
  have hinside : (∑ i ∈ S, f i) ≤ 32 * W + 3 * (B / d ^ 2) := by
    apply (arr_weighted_shell w x hw hx hW hB hd h k).trans
    have hlinear := mul_le_mul_of_nonneg_left hr₂
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hW)
    have hremainder := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self (3 : ℝ)
        (by positivity : 0 ≤ 2 / (4 : ℝ) ^ k)) hB) (sq_nonneg d)
    rw [mul_div_assoc (3 : ℝ) B (d ^ 2)] at hremainder
    change 16 * W * r + (3 - 2 / (4 : ℝ) ^ k) * B / d ^ 2 ≤ _
    linarith only [hlinear, hremainder]
  have houtside : (∑ i ∈ Finset.univ \ S, f i) ≤ W := by
    calc
      _ ≤ ∑ i ∈ Finset.univ \ S, w i := by
        apply Finset.sum_le_sum
        intro i hi
        have hni := (Finset.mem_sdiff.mp hi).2
        have hxi : r < x i := lt_of_not_ge fun hir =>
          hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir⟩)
        have hden : 1 ≤ d + x i := by linarith only [hr₁, hxi, hd]
        change w i / (d + x i) ^ 2 ≤ w i
        exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hden) 2)).mpr
          (le_mul_of_one_le_right (hw i) (one_le_pow₀ hden))
      _ ≤ ∑ i, w i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hw i)
      _ ≤ _ := ht
  change ∑ i, f i ≤ _
  rw [← Finset.sum_sdiff (f := f) (Finset.subset_univ S)]
  linarith only [add_le_add houtside hinside, div_nonneg hB (sq_nonneg d)]

end ChaosF.Proofs
