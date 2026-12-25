module

public import ChaosF.MathlibImports
public import ChaosF.Section6.Proofs.MatchingBudget

@[expose] public section

namespace ChaosF.Proofs

/-- A cubic bound for the cumulative weight gives a quadratic bound for the
inverse-distance sum on a dyadic ball. -/
theorem arr_weighted_potential_shell {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) {W B d : ℝ} (hW : 0 ≤ W) (hd : 0 < d)
    (h : ∀ y ≥ d, ∑ i ∈ Finset.univ.filter (fun i => x i ≤ y), w i ≤ W * y ^ 3 + B)
    (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i => x i ≤ 2 ^ k * d), w i / (d + x i) ≤
      16 * W * (2 ^ k * d) ^ 2 + (3 - 2 / (2 : ℝ) ^ k) * B / d := by
  let S := fun r : ℝ => Finset.univ.filter (fun i => x i ≤ r)
  let f := fun i => w i / (d + x i)
  have hden (a : ℝ) (ha : 0 < a) (V : Finset (Fin n)) (hV : ∀ i ∈ V, a ≤ d + x i) :
      (∑ i ∈ V, f i) ≤ (∑ i ∈ V, w i) / a := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi =>
      div_le_div_of_nonneg_left (hw i) ha (hV i hi)
  change ∑ i ∈ S (2 ^ k * d), f i ≤ _
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc
      _ ≤ (∑ i ∈ S d, w i) / d := hden d hd _ (fun i _ => le_add_of_nonneg_right (hx i))
      _ ≤ (W * d ^ 3 + B) / d := div_le_div_of_nonneg_right (h d le_rfl) hd.le
      _ = W * d ^ 2 + B / d := by
        field_simp [hd.ne']
      _ ≤ _ := by
        rw [show (3 : ℝ) - 2 = 1 by norm_num, one_mul]
        linarith [mul_nonneg hW (sq_nonneg d)]
  | succ k ih =>
    let r := (2 : ℝ) ^ k * d
    have hrge : d ≤ r := by
      have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      simpa only [r, one_mul] using mul_le_mul_of_nonneg_right hpow hd.le
    have hr : 0 < r := hd.trans_le hrge
    have hr₂ : (2 : ℝ) ^ (k + 1) * d = 2 * r := by
      dsimp [r]
      rw [pow_succ]
      ring
    have hsub : S r ⊆ S (2 * r) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'.trans (by linarith [hr.le])⟩
    have hV (i) (hi : i ∈ S (2 * r) \ S r) : r ≤ d + x i := by
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hx' : r < x i := lt_of_not_ge fun hi' =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩)
      linarith
    have hAnn : (∑ i ∈ S (2 * r) \ S r, f i) ≤ 8 * W * r ^ 2 + B / r := calc
      _ ≤ (∑ i ∈ S (2 * r) \ S r, w i) / r := hden r hr _ hV
      _ ≤ (∑ i ∈ S (2 * r), w i) / r :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hw i))
          hr.le
      _ ≤ (W * (2 * r) ^ 3 + B) / r :=
        div_le_div_of_nonneg_right (h _ (by linarith [hr.le])) hr.le
      _ = _ := by
        field_simp [hr.ne']
        ring
    have hgeom : (3 - 2 / (2 : ℝ) ^ (k + 1)) * B / d =
        (3 - 2 / (2 : ℝ) ^ k) * B / d + B / r := by
      dsimp only [r]
      rw [pow_succ]
      field_simp [hd.ne', show (2 : ℝ) ^ k ≠ 0 by positivity]
      ring
    rw [hr₂, ← Finset.sum_sdiff (f := f) hsub, hgeom]
    have hi : ∑ i ∈ S r, f i ≤ 16 * W * r ^ 2 + (3 - 2 / (2 : ℝ) ^ k) * B / d := ih
    rw [mul_pow]
    linarith only [add_le_add hAnn hi, mul_nonneg hW (sq_nonneg r)]

/-- A cubic local weight bound and a total weight bound control the full inverse-distance sum. -/
theorem arr_weighted_potential {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) {W B d : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (hd : 0 < d)
    (hd1 : d ≤ 1) (ht : ∑ i, w i ≤ W)
    (h : ∀ y ≥ d, ∑ i ∈ Finset.univ.filter (fun i => x i ≤ y), w i ≤ W * y ^ 3 + B) :
    ∑ i, w i / (d + x i) ≤ 80 * (W + B / d) := by
  obtain ⟨k, hk₁, hk₂⟩ := S6.matching_dyadic (1 / d)
    ((le_div_iff₀ hd).mpr (by simpa only [one_mul] using hd1))
  let r := (2 : ℝ) ^ k * d
  have hr₁ : 1 ≤ r := (div_le_iff₀ hd).mp hk₁
  have hr₂ : r ≤ 2 := by
    have hp := mul_le_mul_of_nonneg_right hk₂ hd.le
    rw [mul_assoc, div_mul_cancel₀ _ hd.ne', mul_one] at hp
    exact hp
  let S := Finset.univ.filter (fun i => x i ≤ r)
  let f := fun i => w i / (d + x i)
  have hinside : (∑ i ∈ S, f i) ≤ 64 * W + 3 * (B / d) := by
    apply (arr_weighted_potential_shell w x hw hx hW hd h k).trans
    have hlinear := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hr₁) hr₂ 2)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hW)
    have hremainder := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self (3 : ℝ)
        (by positivity : 0 ≤ 2 / (2 : ℝ) ^ k)) hB) hd.le
    rw [mul_div_assoc (3 : ℝ) B d] at hremainder
    change 16 * W * r ^ 2 + (3 - 2 / (2 : ℝ) ^ k) * B / d ≤ _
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
        change w i / (d + x i) ≤ w i
        exact (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr
          (le_mul_of_one_le_right (hw i) hden)
      _ ≤ ∑ i, w i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hw i)
      _ ≤ _ := ht
  change ∑ i, f i ≤ _
  rw [← Finset.sum_sdiff (f := f) (Finset.subset_univ S)]
  linarith only [add_le_add houtside hinside, hW, div_nonneg hB hd.le]

end ChaosF.Proofs
